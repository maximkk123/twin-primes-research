"""Exact certificate of 24 jumps in (675, 1350] with full verification of the tail.

Run without arguments using Python 3.10 or later. This uses only integer
arithmetic. Verification is independent of the original search for the input.
"""
from math import gcd, isqrt, prod

W = 14110012801943408310471933264968860255944498090848153813489481009630540892620198893178429159053616905425374956820322810842179584835489018193307557883327103547213159043152897666782857482764654219237013405537218470265960588519618959717896910937658961
FACTORS = [17, 47, 53, 59, 61, 71, 73, 79, 83, 89, 97, 107, 109, 113, 131, 137, 149,
           151, 157, 163, 167, 173, 179, 181, 193, 197, 211, 223, 227, 229,
           233, 239, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311, 313,
           317, 331, 337, 347, 353, 359, 379, 383, 389, 397, 401, 409]
WORD = [(961, 991), (1011, 883), (1299, 1321), (1727, 727), (1793, 1291), (2567,
           1093), (2599, 691), (3121, 1303), (3306, 1021), (3694, 757),
           (3739, 751), (4347, 733), (4528, 1039), (5423, 1213), (6287,
           1153), (6985, 829), (7365, 1249), (7401, 1033), (7863, 1231),
           (8488, 811), (8965, 859), (9102, 1201), (9694, 1171), (10043,
           853)]
DISC = 2
PLUS_BASE = 2
MINUS_BASE = 1

def require(test):
    if not test:
        raise ArithmeticError("Certificate verification failed")

def small(p):
    require(2 <= p <= 1350 and all(p % j for j in range(2, isqrt(p) + 1)))

def pocklington(N, factors, bases):
    F = prod(factors)
    require(F > 1 and (N - 1) % F == 0 and F * F > N > 1)
    left = set(factors)
    for a in bases:
        if not (1 < a < N and pow(a, N - 1, N) == 1):
            continue
        left = {q for q in left if gcd(pow(a, (N - 1) // q, N) - 1, N) != 1}
        if not left:
            return
    require(False)

def norm_one_test(N, factors, D, b):
    F = prod(factors)
    require(N > 1 and gcd(2 * D, N) == 1 and (N + 1) % F == 0)
    require((F - 1) ** 2 > N)
    inv = pow(b * b - D, -1, N)
    x, y = (b * b + D) * inv % N, 2 * b * inv % N
    require((x * x - D * y * y) % N == 1)

    def power(e):
        u, v = 1, 0
        for bit in bin(e)[2:]:
            u, v = (u * u + D * v * v) % N, 2 * u * v % N
            if bit == "1":
                u, v = (u * x + D * v * y) % N, (u * y + v * x) % N
        return u, v

    require(power(N + 1) == (1, 0))
    for q in set(factors):
        u, v = power((N + 1) // q)
        require(gcd(u - 1, v, N) == 1)

def verify():
    for q in FACTORS + [2, 3, 13]:
        small(q)
    pocklington(W, FACTORS, range(2, 100))
    n = 156 * (W - 1)
    P = (n - 155) * (n + 156)
    factors = [2, 2, 3, 13, W]
    pocklington(P + 1, factors, [PLUS_BASE])
    norm_one_test(P - 1, factors, DISC, MINUS_BASE)
    require(len(WORD) == len(set(p for _, p in WORD)) == 24)
    require(all(675 < p <= 1350 for _, p in WORD))
    for _, p in WORD:
        small(p)
    A = n * n - 1
    C = n * (n + 1)
    primes = [p for p in range(2, 1351)
              if all(p % r for r in range(2, isqrt(p) + 1))]
    actual = []
    for k in range(1, WORD[-1][0] + 1):
        require(A > 0 and C == A + n + k)
        d = gcd(A, (n + k) ** 2 - 1)
        if d > 1:
            require((n + k) % d == 1)
            require([q for q in primes if (C * C - 1) % q == 0] == [d])
            require((C - 1) % d == 0 and (C - 1) % (d * d) != 0)
            actual.append((k, d))
            C -= d - 1
        A -= d
    require(actual == WORD)
    require(n * (n + 1) - C == 24180 and C == P)
    require(0 < A < P - 1 and A + n + WORD[-1][0] + 1 == P)
    # If 0 < A < P-1 and P±1 are prime, all subsequent GCDs equal one.
    print("n =", n)
    print("P =", P)
    print("digits", len(str(n)), len(str(P)))
    print("certified: W, P-1, P+1 prime; events =", len(actual),
          "j =", actual[-1][0], "G =", max(d for k, d in actual),
          "Delta =", n * (n + 1) - P)
    return n, P

if __name__ == "__main__":
    verify()
