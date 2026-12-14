"""Finite checks for the transfer lemma, including lifts at divisors of M.
Run with standard Python 3.10+ and assertions on. These checks do not prove
asymptotic estimates. The small random models have no stopping at fuel zero.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod


def power_limit(p, x):
    e = 0
    while p**e <= x:
        e += 1
    return e


def projected(n, M, H, X):
    a = (n*n - 1) % M
    word = []
    m = 1
    for t in range(n+1, n+1+H):
        e = gcd(a, t*t-1, M)
        m = lcm(m, e)
        if m > X:
            return None
        a = (a-e) % M
        word.append(e)
    return (m, n % m), tuple(word)


def records(X, H, primes, caps):
    # Build records using only the required word, with no thinning.
    out = {}
    for vs in product(*(range(c) for c in caps)):
        m = prod(p**v for p, v in zip(primes, vs))
        if m > X:
            continue
        for b in range(m):
            key, word = projected(b, m, H, X)
            if key[0] != m:
                continue
            bans = []
            for p, v in zip(primes, vs):
                q = p**(v+1)
                # n=b+mu gives all p next digits in some order.
                banned = set()
                for u in range(p):
                    n = b+m*u
                    a = n*n-1
                    for k, e in enumerate(word, start=1):
                        possible = gcd(a, (n+k)**2-1, q)
                        if possible != gcd(e, q):
                            banned.add(u)
                            break
                        a -= e
                bans.append(F(len(banned), p))
            # Keep even g=1 here. It has zero mass with all powers enabled,
            # but a disabled next digit can still produce that model word.
            out[key] = (word, vs, bans)
    return out


def check_model(X, H, primes, tsets):
    caps = tuple(power_limit(p, X) for p in primes)
    entries = records(X, H, primes, caps)
    expected = [Counter() for _ in tsets]
    trials = 0
    for ex in product(*(range(c+1) for c in caps)):
        q = prod(p**v for p, v in zip(primes, ex))
        counts = Counter()
        for b in range(q):
            result = projected(b, q, H, X)
            trials += 1
            if result is None:
                continue
            key, word = result
            assert key in entries and word == entries[key][0]
            counts[key] += 1
        for i, ts in enumerate(tsets):
            prob = prod(t**v * (1 if v == c else 1-t)
                        for t, v, c in zip(ts, ex, caps))
            for key, cnt in counts.items():
                expected[i][key] += prob*F(cnt, q)
    high = exact_lifts = 0
    for (m, b), (_, vs, bans) in entries.items():
        high += int(max(vs) >= 2)
        exact_lifts += int(any(v and g for v, g in zip(vs, bans)))
        for i, ts in enumerate(tsets):
            pred = F(1,m)*prod(t**v * (1-t*g)
                              for t, v, g in zip(ts, vs, bans))
            assert expected[i][m,b] == pred, (m, b, ts, pred, expected[i][m,b])
    for row in expected:
        assert sum(row.values()) <= 1
    print("model", X, H, primes, "inputs", trials, "records", len(entries),
          "higher powers", high, "next-digit bans", exact_lifts)
    return high, exact_lifts


def check_small_group():
    # Integer mesh for the proof with ramp f, without rounding probabilities.
    # Test the variance comparison and tilted subset-sum identity separately.
    cases = 0
    for weights in product((1,2,4), repeat=4):
        for gs in ((F(1,3), F(2,5), F(3,5), F(6,7)), (F(0), F(1,5), F(4,5), F(1,7))):
            for t in (F(1,2), F(9,10), F(1)):
                odds = [g/(1-g) for g in gs]
                Q = prod(1+r*t**w for r,w in zip(odds,weights))
                ps = [r*t**w/(1+r*t**w) for r,w in zip(odds,weights)]
                for b in range(5):
                    a, v, eta = b+1, 1, max(weights)
                    c = a+v+eta
                    E = E2 = P = G = rhs = var_bound = F(0)
                    ramp = lambda x: min(1,max(0,F(x-a,v)))
                    for bits in product((0,1), repeat=len(weights)):
                        V = sum(i*w for i,w in zip(bits,weights))
                        prob = prod(p if i else 1-p for p,i in zip(ps,bits))
                        E += prob*ramp(V)
                        E2 += prob*ramp(V)**2
                        P += prob*int(a<=V<=c)
                        if V <= c:
                            G += prod(r for r,i in zip(odds,bits) if i)
                            rhs += Q*prob/t**V
                        for i,w,p in zip(bits,weights,ps):
                            if i:
                                var_bound += prob*(1-p)*(ramp(V)-ramp(V-w))**2
                    assert E2-E*E <= var_bound <= P*eta*c/(v*v)
                    assert E2-E*E >= E*(1-E)-P/4
                    assert G == rhs
                    assert 1/Q <= prod(1-g*t**w for g,w in zip(gs,weights))
                    cases += 1
    print("small group exact comparisons", cases)


def check_large_group():
    cases = 0
    for gs in product((F(0), F(2,3), F(4,5)), repeat=6):
        H = sum(gs)
        for k in (1,2,3):
            poly = [F(1)] + [F(0)]*k
            for g in gs:
                for i in range(k,0,-1):
                    poly[i] += poly[i-1]*g/(1-g)
            G = sum(poly)
            if H > 2*k:
                assert G*prod(range(1,k+1)) >= (H/2)**k
            t = F(1,2)/(1+H)
            assert prod(1-t*g for g in gs) >= 1-t*H >= F(1,2)
            cases += 1
    print("large group comparisons", cases)


def root_bound(d):
    bound = 1
    p = 3
    while p*p <= d:
        e = 0
        while d % p == 0:
            e += 1
            d //= p
        if e:
            bound *= 2*p**(e//2)
        p += 2
    return bound*(2 if d > 1 else 1)


def check_near_divisors():
    cases = roots = 0
    for m in range(1,28,2):
        for b in range(m):
            # A label s is fixed for the pair (m,b); primality is immaterial.
            s = (b*b+b+2*m)%(2*m)
            for ell in range(1,22,2):
                d = m*ell
                for a in (1,2):
                    for eps in (-1,1):
                        nr = 0
                        for u in range(-(d//2),d//2+1):
                            v = u*u+u-s+eps
                            p, rem = divmod(v,ell)
                            lhs = a*u*u+(a+ell)*u+a*(eps-s)-ell*b
                            assert (lhs%d == 0) == (rem == 0 and (u+a*p-b)%m == 0)
                            if lhs%d == 0:
                                n = u+a*p
                                assert n*n+n-s+eps == p*(ell+a*(n+u+1))
                                nr += 1
                        assert nr <= root_bound(d)
                        roots += nr
                        cases += 1
    print("quadratic congruences", cases, "roots", roots)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    rows = []
    for X,H,primes in [(9,162,(3,5,7)),(45,90,(3,5)),(49,60,(3,7)),
                       (175,8,(5,7))]:
        sets = [(F(0),)*len(primes), (F(1),)*len(primes),
                tuple(F(p-2,p) for p in primes),
                tuple(F(i+1,i+2) for i in range(len(primes)))]
        rows.append(check_model(X,H,primes,sets))
    assert sum(x for x,y in rows) and sum(y for x,y in rows)
    check_small_group()
    check_large_group()
    check_near_divisors()
    print("OK")
