"""Checks for Sections 17 and 18. Requires Python 3.10+ and check_twin.py.

We check individual identities and exact recovery of the model after
stopping. The statistics below cannot establish asymptotic bounds.
"""
from collections import Counter
from itertools import product
from math import gcd, isqrt, lcm

from check_twin import chain, prime, require, factor_powers


def mobius(m):
    if m == 1:
        return 1
    sign = 1
    for p, q in factor_powers(m):
        if p != q:
            return 0
        sign *= -1
    return sign


def kronecker(D, m):
    # For odd m compute (D/m) from the prime divisors of m.
    result = 1
    for p, q in factor_powers(m):
        h = pow(D, (p-1)//2, p)
        while q > 1:
            result *= h if h in (0, 1) else -1
            q //= p
    return result


def roots(count):
    for s, sigma in product(range(0, 14, 2), (-1, 1)):
        D = 4*(s+sigma)+1
        require(D % 8 == 5, s, sigma)
        F = lambda r: r*r+r-s-sigma
        W = 2*abs(D)
        for d in range(3, 1100, 2):
            if gcd(d, W) > 1:
                continue
            rs = [r for r in range(d) if F(r) % d == 0]
            rho = sum(mobius(c)*kronecker(D, v)
                      for c in range(1, isqrt(d)+1) if d % (c*c) == 0
                      for v in range(1, d//(c*c)+1, 2) if d % (v*c*c) == 0)
            require(rho == len(rs), D, d, rs, rho)
            require(not rs or kronecker(D, d) == 1, D, d, rs)
            count["root_moduli"] += 1
            for R in (W, 2*W, 3*W):
                if gcd(R,d) > 1 or d <= R*R+R+s+2:
                    continue
                ri, di = pow(R, -1, d), pow(d, -1, R)
                for r, b in product(rs, range(R)):
                    y = (r-b)*ri % d
                    require((r % R == b) == (R*y < d), d, R, r, b)
                    require((R*ri+d*di-1) % (R*d) == 0, R, d)
                    count["reciprocity"] += 1


def plane(x,p,v,D,l,count):
    # Two points in one cell yield a short normal vector.
    b = 1
    while (b+1)**3 < l:
        b += 1
    old = {}
    grad = (2*x,-4*v,-4*p)
    for k in range(l):
        w = tuple(k*u % l for u in grad)
        key = tuple(u*b//l for u in w)
        if key in old:
            k0, w0 = old[key]
            a, e, f = tuple(u-v0 for u,v0 in zip(w,w0))
            require(max(abs(a),abs(e),abs(f))*b <= l, l, w, w0)
            # The off-diagonal entry of B^{-1} equals -1/2.
            require((a*a-e*f-4*D*(k-k0)**2) % l == 0, l, D, w, w0)
            require((a*a-e*f) % l != 0, l, D, w, w0)
            count["plane_normals"] += 1
            return
        old[key] = (k,w)
    raise AssertionError((D,l))


def surface(n,p,r,s,sigma,j,u,l,tau,count):
    m = n//p+1
    x = 2*n+1
    D = 1+4*(s+sigma)
    v = (n*n+n-s-sigma)//p
    c = tau-sigma-j
    b = tau-sigma-1+u
    require(x*x-4*p*v == D and n == (m-1)*p+r, n, p)
    require((m*p-c) % l == 0 and (p*(v-1)-b) % l == 0, n,p,l)
    count["post_divisors"] += 1
    if l == p:
        require(j+2 >= p or (j == 2 and sigma == -1 and tau == 1 and (1+u) % p == 0), n,p,l)
    if l <= max(m,abs(c)) or D % l == 0 or p == l:
        return
    require(c != 0 and (c*(v-1)-m*b) % l == 0, n,p,l,c,v,b)
    A1 = (m*p-c)//l
    A2 = (c*(v-1)-m*b)//l
    require(m*c*x*x == D*m*c+4*(A1*l+c)*(A2*l+c+m*b), n,p,l)
    if A1*A2:
        # Discriminant of the equation for mc*x^2.
        a = 4*A1*A2
        e = 4*(A1*(c+m*b)+c*A2)
        f = D*m*c+4*c*(c+m*b)
        require(e*e != 4*a*f, n,p,l,D)
        count["conics"] += 1
    if l <= 2000:
        plane(x,p,v,D,l,count)


def actual(count):
    for n in range(100, 2350):
        events,*_ = chain(n)
        for i, (k,p,s,*_) in enumerate(events[:10]):
            if p < 23 or not prime(p):
                continue
            k0 = events[i-1][0] if i else 0
            sigma = 1 if (n+k) % p == 1 else -1
            r = n % p
            if min(r, p-r) <= k0+2:
                continue
            m = n//p+1
            require(k == p-r+sigma and n+k == m*p+sigma and 1 <= k-k0 <= p, n,k,p)
            count["jumps"] += 1
            count["p_ge_n_half"] += p*2 >= n
            for kh, d, sh, *_ in events[i+1:i+16]:
                j = kh-k
                t = m*p+sigma+j
                u = sh-s-p+1
                C = n*n+n-s-p+1-u
                require(d == gcd(C-t, t*t-1) and u >= 0 and u % 2 == 0, n, kh)
                for l,q in factor_powers(d):
                    tau = 1 if t % l == 1 else -1
                    require((t-tau) % q == (C-tau) % q == 0, n, k, p, q)
                    surface(n,p,r,s,sigma,j,u,l,tau,count)


def stopped(n,p,moduli):
    # Check that the record is exact even when stopping inside a subtraction.
    M, u, i = 1, 0, 0
    for j in range(1,10):
        C = n*n+n-p+1-u
        t = 2*p+1+j
        a, b = C-t, t*t-1
        d = 1
        for l,cap in moduli:
            q = l
            while q <= cap and a % q == b % q == 0:
                d *= l
                M = lcm(M,q)
                if q == cap or M > 12:
                    return M,j,i,l,q
                q *= l
        u += d-1
        i += d > 1
        if i >= 4:
            break
    return M,j,i,0,0


def model(count):
    # Two independent coordinates. The records must define direct products.
    moduli = ((3,27),(5,25))
    length = 27*25
    records = {}
    for n in range(length):
        for p in range(1,length):
            if gcd(p,length) > 1:
                continue
            M,j,i,l,q = stopped(n,p,moduli)
            radix = gcd(length, M*(3 if M % 3 == 0 else 1)*(5 if M % 5 == 0 else 1))
            key = M,j,i,l,q,n % radix,p % radix
            if key not in records:
                records[key] = [0,set(),set()]
            sets = records[key]
            sets[0] += 1
            for index, (_,cap) in enumerate(moduli):
                sets[index+1].add((n % cap,p % cap))
            count["states"] += 1
    for key, (size,X,Y) in records.items():
        require(len(X)*len(Y) == size, key, size, len(X), len(Y))
        count["cylinders"] += 1
        count["early_stop"] += bool(key[3])


def two_characters(count):
    for s in range(0,200000,2):
        f = (4*s+5)*(4*s-3)
        require(f < 0 or f != isqrt(f)**2, s, f)
        count["discriminants"] += 1
    require(18985*5267 < 99999*1000, "levels 1")
    require(23430*4267 < 99999*1000, "levels 2")


if __name__ == "__main__":
    count = Counter()
    for test in (roots,actual,model,two_characters):
        test(count)
    print("OK", sorted(count.items()))
