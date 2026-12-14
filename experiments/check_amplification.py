"""Finite congruences in Sections 15 and 16 and a path with 12 mixed jumps.
Use Python 3.10+ and the standard library. Run without -O.
"""
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod


def allowed(p):
    return [n for n in range(p) if (n*n*(n+1)*(n+1)-1) % p]


def test_word(p, n, k, shift, word):
    """shift is S after the large GCD, before corrections."""
    C = n*(n+1)-shift
    for j, d in enumerate(word, 1):
        t = n+k+j
        if gcd(C-t, t*t-1, p) != gcd(d, p):
            return False
        C -= d-1
    return (C*C-1) % p != 0


def first_word(d):
    if d % 3 == 2:
        return (3,)
    if d % 5 == 2:
        return (5, 3)
    return ()


def first_test():
    words = [(3,), (5, 3), ()]
    rows = []
    for w in words:
        row = []
        for p, k in zip((3, 5, 7, 11), (1, 2, 0, 0)):
            ds = {d % p for d in range(1, 1156)
                  if gcd(d, 1155) == 1 and first_word(d) == w}
            counts = []
            for d in ds:
                valid = [n for n in allowed(p) if test_word(p, n, k, d-1, w)]
                for n in valid:
                    assert any(all((v+k+j)**2 % (p*p) != 1
                                   for j, f in enumerate(w, 1) if f % p == 0)
                               for v in range(n, p*p, p))
                counts.append(len(valid))
            row.append(min(counts))
        rows.append(row)
    assert rows == [[1, 2, 2, 5], [1, 1, 1, 5], [2, 2, 1, 5]]
    print("first correction", rows)


def second_words():
    """Possible corrections at 3, 5 and 7 when n+k_2 = 4 mod 315."""
    R = set()
    for c in range(315):
        if c % 3 == 1:
            continue
        C = c
        word = []
        while gcd(C*C-1, 105) > 1:
            assert len(word) < 16
            t = 5+len(word)
            d = gcd(C-t, t*t-1, 315)
            word.append(d)
            C -= d-1
        R.add(tuple(word))
    assert len(R) == 36 and max(map(len, R)) == 16
    for t in range(5, 21):
        # If the exponent is bounded by the modulus 315, the next power
        # of the corresponding prime no longer divides t^2-1.
        for p, q in ((3, 27), (5, 25), (7, 49)):
            assert (t*t-1) % q
    print("second correction", len(R), max(map(len, R)))
    return sorted(R)


def large_local(words):
    count = 0
    bounds = []
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        @lru_cache(None)
        def after(k, s, w):
            return sum(1 << n for n in allowed(p) if test_word(p, n, k, s, w))

        size = p
        for w in ((), (3,), (5, 3)):
            for s in range(p-1):
                a = after(0, s, w)
                k2 = 4 if p == 11 and (w, s) in (((), 1), ((5, 3), 6)) else 0
                for v in words:
                    for s2 in range(p):
                        passed = a & after(k2, s2, v)
                        assert passed
                        size = min(size, passed.bit_count())
                        count += 1
        bounds.append((p, size))
    print("local tests", count, bounds)


def crt(n, m, c, q):
    assert gcd(m, q) == 1
    return n + m * (((c-n)*pow(m, -1, q)) % q), m*q


def rough(value, product):
    b = abs(value)
    assert b > 0
    g = gcd(b, product)
    while g > 1:
        b //= g
        g = gcd(b, product)
    return b


def finite_example():
    indices = [270, 273, 342, 351, 384, 489, 495, 584, 684, 700, 732, 743]
    primes = [p for p in range(3, 903, 2) if all(p % q for q in range(2, p))]
    small = prod(primes)
    n, m = 0, 1
    shifts = [0]
    targets = {}
    for k in indices:
        s = shifts[-1]
        a = rough((k-1)**2-k-s, small)
        b = rough((k+1)**2-k-s, small)
        assert a > 1 and b > 1
        n, m = crt(n, m, 1-k, a)
        n, m = crt(n, m, -1-k, b)
        targets[k] = (a, b)
        shifts.append(s+a*b-1)
    for p in primes:
        ban = {(s+eps) % p for s in shifts[:-1] for eps in (1, -1)}
        r = next(j for j in range(p) if j*(j+1) % p not in ban)
        n, m = crt(n, m, r, p)

    # Check each step independently and exactly. For sign e,
    # gcd(n^2-k-S,n+k-e) = gcd((k-e)^2-k-S,n+k-e).
    # This reduces operand sizes while preserving the result.
    assert n*n > shifts[-1]+indices[-1]
    s = 0
    for k in range(1, indices[-1]+1):
        left = gcd(n+k-1, (k-1)**2-k-s)
        right = gcd(n+k+1, (k+1)**2-k-s)
        assert (left, right) == targets.get(k, (1, 1))
        assert gcd(left, right) == 1
        s += left*right-1
    assert s == shifts[-1]
    d = prod(targets[indices[-1]])
    assert n.bit_length() == 121470 and d.bit_length() == 60126
    assert 100000*(d.bit_length()-1) > 49497*n.bit_length()
    def digits(x):
        r = x.bit_length()*30103//100000+1
        while 10**(r-1) > x:
            r -= 1
        assert x < 10**r
        return r
    print("12 actual jumps", indices)
    print("digits of n and last jump", digits(n), digits(d))
    raw = n.to_bytes((n.bit_length()+7)//8, "big")
    print("SHA256 of n in unsigned big-endian", sha256(raw).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    first_test()
    large_local(second_words())
    finite_example()
