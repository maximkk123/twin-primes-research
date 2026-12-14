"""Exact checks for the research note on the GCD recursion, Python 3.10+.

This is a finite test of identities and the indicated numerical coefficients.
No numerical test in this file establishes an asymptotic result about primes.
Run without the -O or -OO option so that assertions are enabled.
"""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod


def exp_lower(x):
    """Lower bound by 25 terms for x >= 0."""
    assert x >= 0
    term = total = F(1)
    for k in range(1, 25):
        term = term*x/k
        total += term
    return total


def exp_upper_small(x):
    assert 0 <= x <= 3
    term = total = F(1)
    for k in range(1, 25):
        term = term*x/k
        total += term
    return total + term*x/25 / (1-x/26)


def sqrt_bounds(x):
    mult = 10**12
    t = isqrt(x.numerator*mult**2 // x.denominator)
    u, v = F(t, mult), F(t+1, mult)
    assert u*u <= x < v*v
    return u, v


def inv_exp(x):
    return 1/exp_lower(x)


def sum_bound(a, b, c, start, m):
    """Upper bound for sum exp(c-g(i)) by a finite sum and convexity."""
    assert 0 <= start <= m and m >= 1 and c <= 0

    def g(t):
        u, v = sqrt_bounds(a*a + 4*b*t)
        return (u-a)/2, (v-a)/2

    z = sum(inv_exp(g(t)[0]-c) for t in range(start, m))
    lo, hi = g(F(2*m-1, 2))
    return z + (2*hi+a+2)/b * inv_exp(lo-c)


def check_constants():
    # Bound for one third of the width, section 1.
    v, c = F(11, 50), F(4, 3)
    assert 1/(c*v)-c > 2 and 1+1/c+2*v < F(7, 3)
    assert exp_lower(c) > F(29, 8)
    base = F(33, 500)*F(4+16+27+144, 25)
    assert base == F(6303, 12500) > F(1, 2)

    # Refined dissection, section 4.
    z = F(191, 500)
    b = 1/z
    assert exp_upper_small(F(8, 5)) < 5
    assert exp_lower(b-1) > 5 and exp_lower(F(2)) > 7
    u0 = sum_bound(F(18, 5), F(13, 5), -1, 0, 4)
    u1 = F(1, 8) + sum_bound(b, b, 1-b, 1, 1)
    a = 4*b/3
    u2 = F(1, 6) + sum_bound(a, b, 1-a, 0, 1)
    assert u0 < F(9989, 10000)
    assert u1 < F(3951, 10000)
    assert u2 < F(3885, 10000)
    bound = 3*z*F(3+3*4+6*9, 16)*F(7, 22)**2
    assert bound == F(1937313, 3872000) > F(1, 2)
    print("Rational comparisons OK. Upper bounds rounded up to 1e-8:",
          [(u*10**8).__ceil__() for u in (u0, u1, u2)])
    print("Two lower bounds:", base, bound)


def pell_record(x, a, dm, d, dp):
    """The middle clock x has d and nonzero neighbours dm, dp."""
    y = a // d
    assert a == y*d and y >= 2
    assert (3*y) % dm == (3*(y-1)) % dp == 0
    e, f = 3*y//dm, 3*(y-1)//dp
    qm, qp = x*(x-2)//dm, x*(x+2)//dp
    K = e*qp-f*qm
    assert K > 0
    assert K*dm*d*dp == 3*(4*x*a+x*(x-2)*d)
    z = 2*y-1
    assert 4*e*f*((x+z)**2-1) == (4*e*f+3*K)*(z*z-1)
    return e, f, K


def check_run(n, a0, length, canonical):
    data = []
    a, spending, M = a0, 0, 1
    hits = []
    counters = [0]*8
    for k in range(1, length+1):
        if not a:
            break
        t = n+k
        Q = t*t-1
        d = gcd(a, Q)
        assert not (a+t) % 2 and d % 2 == 1
        zminus, zplus = gcd(t-1, d), gcd(t+1, d)
        assert zminus*zplus == d
        b = min(zminus, zplus)
        sign = -1 if zminus >= zplus else 1
        q = (t+sign)//max(zminus, zplus)
        assert d*q == b*(t+sign)
        assert (t-sign) % b == 0
        assert (a*q) % (t+sign) == ((a-d)*q) % (t+sign) == 0
        if data:
            u, fuel, prev, ps, pq, B = data[-1]
            assert u+1 == t and (fuel-prev)*Q >= a*B
            assert (fuel-prev)*Q > a*B or a == 0
        if d > 1:
            counters[1] += 1
            if canonical:
                assert a == n*n-k-spending
                R1 = k*k-3*k+1-spending
                R2 = k*k+k+1-spending
                assert R1 % 2 and R2 % 2 and (R1*R2) % d == 0
                g = gcd(M, d)
                assert (n*n-k-spending) % g == 0
                g1, g2 = gcd(g, t-1), gcd(g, t+1)
                assert g1*g2 == g
                assert not R1 % g1 and not R2 % g2
                assert not (4*k) % gcd(R1//g1, g2)
                assert not (4*k) % gcd(R2//g2, g1)
                assert not (R1//g1 * (R2//g2)) % (d//g)
                assert lcm(M,d) == (M//g)*d
                counters[2] += int(g > 1)
                M = lcm(M, d)
                # First hits in a phase versus roots at another target clock.
                for k0, s0, d0 in hits:
                    common = gcd(Q, d0)
                    if common > 1:
                        B0 = prod((sig-k)*(sig-k+1)-s0+tau
                                  for sig in (-1, 1) for tau in (-1, 1))
                        assert B0 % 2 and B0 % common == 0
                        counters[3] += 1
            for k0, s0, d0 in hits:
                h = k-k0
                common = gcd(d0, d)
                if h == 2:
                    assert 3 % common == 0
                else:
                    assert not (h*(h-2)*(h+2)) % common
                if common > 3:
                    u = gcd(common, h)
                    v = gcd(common, h+2)
                    w = gcd(common, abs(h-2))
                    assert h > 2 and u*v*w == common
            hits.append((k, spending, d))
        if k % 5 == 0 or d != 1:
            for h in range(1, min(len(data), 5)+1):
                u, fuel, d0, s0, q0, B = data[-h]
                inside = sum(x[2] for x in data[-h+1:]) if h > 1 else 0
                assert fuel-d0 == a+inside
                num = (fuel-d0)*Q-a*B
                assert num == (fuel-d0)*(Q-B)+inside*B
                assert num % (d0*d) == 0
                left, right = u+s0, t+sign
                num2 = (fuel-d0)*right - a*left
                assert num2 == (h+sign-s0)*(fuel-d0)+inside*left
                assert not (num2*q0*q) % (left*right)
                if right == left:
                    assert h == 2 and gcd(d0, d) <= 3
                counters[4] += 1
        if len(data) >= 2:
            dm, dc, midfuel = data[-2][2], data[-1][2], data[-1][1]
            cur = pell_record(t-1, midfuel, dm, dc, d)
            counters[5] += 1
            if len(data) >= 4:
                x = t-2
                e, f, K = pell_record(x-1, data[-3][1], data[-4][2], data[-3][2], dm)
                g, h, K1 = cur
                S = e*K1+h*K
                assert e*data[-4][2] == f*dm+3 and h*d == g*dm-3
                assert not (3*S+4*e*h*(f+g)-4*e*h*(f-g)*x) % dm
                assert not (3*S+8*e*h*f)*(3*S+8*e*h*g) % dm
                counters[6] += 1
                counters[7] += int(dm > 1 and (min(f, g) > 1))
        data.append((t, a, d, sign, q, Q))
        a -= d
        spending += d-1
        counters[0] += 1
    return counters


def test_paths():
    counts = [0]*8
    for n in range(2, 403):
        cc = check_run(n, n*n-1, 3*n, True)
        counts = [i+j for i,j in zip(counts,cc)]
    # Local paths are also valid for the identities involving neighbours.
    for t in range(3, 154):
        for a in range(10+(t % 2), 500, 2):
            cc = check_run(t-1, a, 11, False)
            counts = [i+j for i,j in zip(counts,cc)]
    assert min(counts) > 0
    print("steps, nonunits, repeated parts, target divisors, intervals, triples,",
          "quintuples, nontrivial middle case:", counts)


def check_moment_recursion():
    # Small unrounded model for § 8. Compare with direct convolution.
    for h in (1, 2, 5):
        a = [F(i==0) for i in range(32)]
        for m in range(1, 8):
            b = [sum((a[i-j]/j for j in range(h, i+1)),F(0)) for i in range(32)]
            for j in range(32):
                assert j*b[j] == m*sum(a[:max(0,j-h+1)])
            a=b
    print("Discrete moment recursion OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    check_constants()
    check_moment_recursion()
    test_paths()
