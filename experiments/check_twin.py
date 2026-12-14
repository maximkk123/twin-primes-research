"""Independent finite checks for the notes on the GCD recurrence.

Run with Python 3.10 or later
    python check_twin.py
    python check_twin.py --limit 5000

Only the standard library is required. The checks are finite.
They establish no result for infinitely many inputs.
"""
from argparse import ArgumentParser
from collections import Counter
from math import gcd, isqrt, lcm, prod


def require(test, *context):
    if not test:
        raise AssertionError(context)


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def chain(n, short=True):
    """Exact computation. After n successive unit steps the center is certified."""
    k, a, s, last = 1, n*n-1, 0, 0
    events = []
    while a > 0:
        t = n+k
        d = gcd(a, t*t-1)
        if d > 1:
            require(a == n*n-k-s and d & 1, n, k)
            require(gcd(a, (a+t)**2-1) == d, n, k)
            events.append((k, d, s, a//d, (t*t-1)//d))
            last = k
        elif short and k-last == n:
            # All remaining subtractions are unit steps. In this version,
            # also check primality of the neighbors by trial division.
            require(prime(a+t-1) and prime(a+t+1), n, k, a+t)
            k += a
            a = 0
            break
        s += d-1
        a -= d
        k += 1
    return events, s, n+k, k-1-last


def stopped(events, x):
    return sum(d-1 for k,d,s,h,b in events if s <= x)


def factor_powers(x):
    p = 3
    while p*p <= x:
        if x % p == 0:
            q = 1
            while x % p == 0:
                x //= p
                q *= p
            yield p,q
        p += 2
    if x > 1:
        yield x,x


def shift_check(n, events, counts):
    """Find one shift that makes the signs agree within each GCD."""
    if not events:
        return
    signs, powers, graph = {}, {}, {}
    mixed = False
    for k,d,s,h,b in events:
        c = n*(n+1)-s
        v = []
        for p,q in factor_powers(d):
            sigma = 1 if c % q == 1 else -1
            require((c-sigma) % q == 0, n, k, q)
            signs.setdefault(p,set()).add(sigma)
            powers[p] = max(powers.get(p,1),q)
            graph.setdefault(p,[])
            v.append((p,sigma))
        p0,s0 = v[0]
        for p,u in v[1:]:
            graph[p0].append((p,s0*u))
            graph[p].append((p0,s0*u))
            mixed |= u != s0
    color = {}
    fixed = {p for p in signs if len(signs[p]) == 2}
    for root in sorted(fixed) + sorted(signs):
        if root in color:
            continue
        stack = [(root,1)]
        while stack:
            p,u = stack.pop()
            if (p in fixed and u == -1) or color.get(p,u) != u:
                counts["incompatible_shifts"] += 1
                require(mixed and n != 35,n,p)
                return
            if p in color:
                continue
            color[p] = u
            stack.extend((l,u*r) for l,r in graph[p])
    require(n != 43,n)
    A, M = 0,1
    for p,u in color.items():
        q = powers[p]
        target = 0 if u == 1 else 2*next(iter(signs[p]))
        A += M * ((target-A)*pow(M,-1,q) % q)
        M *= q
    require(M == lcm(*(d for k,d,s,h,b in events)), n)
    for k,d,s,h,b in events:
        x = (n*(n+1)-s-A) % M
        require(x % d in (1,d-1),n,k,A)
        if s:
            require(x >= d-1,n,k,A)
    remaining = sum(d-1 for k,d,s,h,b in events[1:])
    require(remaining <= (n*(n+1)-events[0][1]+1-A) % M,n)
    counts["compatible_mixed" if mixed else "one_side_only"] += 1


def reverse_endpoints(counters, bound=8000):
    """Genuine preimages with a positive remainder before termination."""
    def divisors(m):
        # Consider only odd divisors.
        while m % 2 == 0:
            m //= 2
        for f in range(1,isqrt(m)+1,2):
            if m % f == 0:
                yield f
                if f*f != m:
                    yield m//f
    deepest = (0,0)
    for P in range(6,bound+1,2):
        if prime(P-1) and prime(P+1):
            continue
        state = {0}
        counters["bad_endpoints_tested"] += 1
        for t in range(P-1,2,-1):
            B = t*t-1
            cap = (t-1)**2-1
            previous = set()
            for a in state:
                for f in divisors(gcd(a,B)):
                    if a+f <= cap and gcd(a//f+1, B//f) == 1:
                        previous.add(a+f)
            if not previous:
                break
            require(cap not in previous,P,t)
            deepest = max(deepest,(P-t,P))
            state = previous
    counters["max_reverse_length"], counters["endpoint_at_max"] = deepest


def audit(n, counters):
    events, delta, center, glide = result = chain(n)
    shift_check(n, events, counters)
    if n <= 200:
        require(chain(n, short=False) == result, n, "full path")
    require(center == n*(n+1)-delta and center > n, n)
    require(glide == n*n-1-delta-(events[-1][0] if events else 0), n)
    counters["inputs"] += 1
    counters["events"] += len(events)
    counters["glide_pass"] += glide*glide >= center+1
    counters["loss_ge_half"] += 2*delta >= n*n
    prev, m = 0, 1
    offsets = {k:d for k,d,_,_,_ in events}
    wmax = 0
    for i, (k,d,s,h,b) in enumerate(events):
        t = n+k
        require(0 < k-prev <= min(n,d), n, k, "length")
        require(gcd(h,b) == 1 and h*(t*t-1) == b*(n*n-k-s), n,k)
        require(b > h and (b-h)*d == 2*n*k+k*k+k+s-1, n,k,h,b)
        A = b*b + 4*h*h - h*b*(4*s+1)
        require(A != 0 and (2*h*t+b)**2-h*b*(2*n+1)**2 == A, n,k,h,b)
        counters["pell_checks"] += 1
        counters["square_hb"] += isqrt(h*b)**2 == h*b
        if prime(d) and n*n+n-s-1 > d:
            c0 = n*n+n-s
            q = (c0-1)//d if (c0-1) % d == 0 else (c0+1)//d
            require(q > 1 and k-prev <= q and
                    2*d*d <= (2*n+3*s+2)*d + 2*(n*n+n+1), n,k)
            counters["prime_bounds"] += 1
        elif not prime(d):
            p = next(p for p in range(3,isqrt(d)+1,2) if d%p == 0)
            require(2*k <= 3*s+2*p, n,k,p)
            if s <= n:
                require(d*(b-h) <= 10*n*(isqrt(d)+s+1), n,k,d)
            counters["composite_bounds"] += 1
        require(((k*k-3*k+1-s)*(k*k+k+1-s)) % d == 0, n, k)
        w = k-s-d+1
        if w > wmax:
            require(w == wmax+1 and prime(d) and k-prev == d, n,k,w)
            require(((w+n+n*(n+1)-1)**2-4) % d == 0, n,k)
            counters["new_heights"] += 1
            wmax = w
        if i:
            u, e, old, a1, b1 = events[i-1]
            g = k-u
            gap_sum = (n*n-u-old) - e - (n*n-k-s)
            require(gap_sum == g-1, n,k)
            require(((a1-1)*b-h*b1)*((n+u)**2-1) ==
                    h*b1*(2*(n+u)*g+g*g)+b1*b*gap_sum, n,k)
            counters["pairs"] += 1
        E = 0
        for r in range(1, min(k, 33)):
            f = offsets.get(k-r, 1)
            z = (h*(r*r-2*r)+b*E)*(h*(r*r+2*r)+b*E)
            require(z and z % f == 0, n,k,r,f,z)
            E += f
            counters["reverse_steps"] += 1
        m = lcm(m,d)
        prev = k
    # Recover all clock values up to the last jump from n mod m and m alone.
    a = (n % m)**2-1
    for k in range(1,prev+1):
        d = gcd(a, (n % m+k)**2-1, m)
        require(d == offsets.get(k,1), n,k,m)
        a -= d
    for x in {0, n, n*2, 2*n*n//5, max(0,delta-1),delta}:
        ex = stopped(events,x)
        require((ex <= x) == (delta <= x), n,x,ex,delta)
        require(ex == delta or ex > x, n,x)
    if n in (11,219,827):
        print(f"n={n}  j={prev}  delta={delta}  P={center}  glide={glide}  E_n={stopped(events,n)}")
    if n == 219:
        require((delta,center,glide,stopped(events,n)) == (24000,24180,23894,23970), n)


def roots_check(counters):
    for p in (q for q in range(3, 104) if prime(q)):
        for s in range(0,402,2):
            def symbol(a):
                q = pow(a,(p-1)//2, p)
                return -1 if q == p-1 else q
            roots = sum(((n*(n+1)-s)**2-1) % p == 0 for n in range(p))
            require(roots == 2+symbol(4*s+5)+symbol(4*s-3), p,s)
            require(roots >= 1-symbol((4*s+1)**2-16), p,s)
            counters["root_counts"] += 1


def local_check(counters):
    # Enumerate every residue modulo a small modulus. Check the equivalence
    # between the exact history condition and the product of local conditions.
    powers = (27,25,7,11)
    M = prod(powers)
    hist = Counter()
    for r in range(M):
        a = r*r-1
        path = []
        for k in range(1,13):
            d = gcd(a, (r+k)**2-1, M)
            path.append(d)
            a -= d
        hist[tuple(path)] += 1
    for path, number in hist.items():
        ways = 1
        for prime_power in powers:
            local = 0
            for r in range(prime_power):
                a = r*r-1
                for k, d in enumerate(path,1):
                    if gcd(a,(r+k)**2-1,prime_power) != gcd(d,prime_power):
                        break
                    a -= d
                else:
                    local += 1
            ways *= local
        require(ways == number, path, ways, number)
    counters["local_histories"] = len(hist)
    counters["modulus"] = M


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=5000)
    args = parser.parse_args()
    require(args.limit >= 2)
    counts = Counter()
    for n in range(2,args.limit+1):
        audit(n,counts)
    roots_check(counts)
    local_check(counts)
    reverse_endpoints(counts)
    for k,v in sorted(counts.items()):
        print(f"{k} = {v}")
    print("OK")


if __name__ == "__main__":
    main()
