"""Finite checks for Sections 47 and 48.

Run python check_barrier.py in the directory containing check_twin.py.
These calculations do not verify asymptotic bounds for bilinear sums.
"""
from bisect import bisect_left
from math import gcd, isqrt
from check_twin import chain, prime, require


def no_split(limit):
    """Indicate that there is no prime divisor congruent to 1 modulo 3."""
    is_p = bytearray(b'\1') * (limit + 1)
    is_p[0:2] = b'\0\0'
    ok = bytearray(b'\1') * (limit + 1)
    ok[0] = 0
    for p in range(2, limit + 1):
        if not is_p[p]:
            continue
        if p*p <= limit:
            is_p[p*p::p] = b'\0' * ((limit-p*p)//p+1)
        if p % 3 == 1:
            ok[p::p] = b'\0' * (limit//p)
    return ok


def direct(m):
    """An independent check of the sieve on an initial segment."""
    p = 2
    while p*p <= m:
        if m % p == 0:
            if p % 3 == 1:
                return False
            while m % p == 0:
                m //= p
        p += 1
    return m == 1 or m % 3 != 1


def synthetic():
    # A free even center and an arbitrary starting check.
    tested = rises = fall = stops = 0
    for C0 in range(4, 514, 2):
        for t0 in range(2, C0-1):
            t, C = t0, C0
            a = C-t-1
            g = 0
            last = t
            need = False
            while a:
                t += 1
                g += 1
                d = gcd(a, t*t-1)
                if need:
                    require(d % 3 == 0 and g == 1, t, C, a)
                    fall += 1
                    need = False
                a -= d
                if d == 1:
                    continue
                v = last + C
                C += 1-d
                require(C == a + t + 1 and g <= d, t, v, d)
                tested += 1
                if g == d and v % 3 == 2:
                    rises += 1
                    require(prime(d) and (v*v-4) % d == 0)
                    if d % 3 != 1:
                        if a:
                            need = True
                        else:
                            stops += 1
                g = 0
                last = t
            require(not need)
    return tested, rises, fall, stops


def census(N):
    limit = (2*N+2)**2+5
    ok = no_split(limit)
    for m in range(1, 20001):
        require(bool(ok[m]) == direct(m), m)
    blocks = [v for v in range(5, limit-2, 3) if ok[v-2] and ok[v+2]]
    # For b odd and 3|b, v = 2b+2 is congruent to 8 modulo 12.
    # The strict condition b ∈ 3I also requires that 9 does not divide b.
    lo, hi = N*N, 2*N*N
    chosen = [2*b+2 for b in range(lo+1, hi+1)
              if b % 6 == 3 and b % 9 != 0 and ok[b] and ok[b+2]]
    require(chosen and set(chosen).issubset(blocks))
    mapped = {isqrt(v+1)-1 for v in chosen}
    require(min(mapped) > N and max(mapped) <= 2*N)
    best = (-1, 0)
    hits = events = 0
    for n in range(2, 2*N+1):
        v0 = n*n+2*n
        i = bisect_left(blocks, v0)
        if n in mapped:
            require(blocks[i] <= v0+2*n+2)
        hits += (n > N and i < len(blocks) and blocks[i] <= v0+2*n+2)
        history, _, _, _ = chain(n)
        peak = 0
        events += len(history)
        for k, d, s, _, _ in history:
            peak = max(peak, k-s-(d-1))
        if i < len(blocks):
            require(v0+peak <= blocks[i]+1, n, peak, blocks[i])
        if peak > best[0]:
            best = peak, n
    return len(chosen), len(mapped), hits, events, best


if __name__ == '__main__':
    print("synthetic: events, rises 2 mod 3, immediate falls, final", synthetic())
    print("N=1024: barriers of the special form, distinct starts, all starts "
          "with nearby barrier, events on [2,2048], (peak, first n)", census(1024))
