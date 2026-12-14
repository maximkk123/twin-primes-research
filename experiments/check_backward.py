"""Exact independent checks for the two free coordinates (t,x).

This is not a census of canonical starts. Run python check_backward.py.
The inverse step uses only the odd divisors, even when gcd(x,B) is even.
"""
from functools import lru_cache
from math import gcd, isqrt


@lru_cache(maxsize=256000)
def odd_divisors(n):
    assert n > 0
    while n % 2 == 0:
        n //= 2
    result = []
    for a in range(1, isqrt(n) + 1, 2):
        if n % a == 0:
            result.append(a)
            if a*a != n:
                result.append(n//a)
    return tuple(result)


def predecessors(t, x):
    """All allowed fuel values at time t-1 for the state (t,x)."""
    assert x > 0 and (t+x)%2 == 0
    B = (t-1)*(t-1)-1
    return {x+d for d in odd_divisors(gcd(x, B)) if gcd(x+d, B) == d}


def sources(t, x):
    layer = {x}
    for clock in range(t, 2, -1):
        layer = {previous for y in layer for previous in predecessors(clock, y)}
        if not layer:
            break
    return layer


def advance(t, x, stop):
    while x and t < stop:
        x -= gcd(x, t*t-1)
        t += 1
    return t, x


def main():
    for m in range(1, 2001):
        assert sorted(odd_divisors(m)) == [d for d in range(1,m+1,2) if m%d==0]
    for t in range(3, 35):
        B = t*(t-2)
        for x in range(t%2 or 2, 160, 2):
            assert predecessors(t,x) == {
                v for v in range(x+1,x+B+1,2) if v-gcd(v,B)==x}

    n = 32768
    checked = 0
    exceptions = []
    for t in range(3, n+1):
        B=t*t-1
        for d in odd_divisors(B):
            for h in (1, 2):
                x = h*d
                if x < n//20 or x > 2*n or (x+t)%2 or gcd(x,B) != d:
                    continue
                checked += 1
                starts = sources(t,x)
                if starts:
                    for y in starts:
                        assert y%2==0 and advance(2,y,t) == (t,x)
                    exceptions.append((t,x,d,len(starts),max(starts)))
    assert checked == 271034
    assert exceptions == [(196,25610,12805,69,26402)]
    assert advance(2,26402,100000) == (13002,0)
    for p in (13001,13003):
        assert all(p%d for d in range(2,isqrt(p)+1))
    print("Tested", checked, "states. Exceptions (t,x,d,number,max start):", exceptions)
    print("The 69 histories do not assert a canonical start. OK.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
