"""Exact lower bound in Section 37 of the research notes.

Standard Python 3, no dependencies. All numerical comparisons are rational.
This checks the finite estimates, not the analytic lemmas or infinitude.
Input used from Booker and Browning (DHR table for dimension two):
    4.26645 < beta < 4.26646, 5.35772 < alpha < 5.35773.
"""
from fractions import Fraction as F
from math import factorial

UNIT = 10**54
SCALE = 100
SCORE = 500
CAP = 860


def verify_constants():
    def exp_lower(x):
        return sum(x**j / factorial(j) for j in range(16))

    assert CAP == F('1.72') * SCORE
    assert exp_lower(F('1.72')) > 1/F('.18')
    a = 1 - F(1, 10**12)
    B = F('4.26646')
    assert a*(1-1/F('4.4'))**15 > F('.02')
    assert F('6.36')-1 > F('5.35773')
    assert F('5.36')-1 > B
    assert 1/B < F('.235')
    assert a / (1/F('4.26645')+F(1,10**9)) > F('4.26')
    # The loss in the initial inequality expressed in units F_2(3.26).
    deficit = B*(1-a) + B**2 * F(1,10**9)
    loss = 2*B*deficit / F('4.26')**2
    assert loss < F(9,10**9)

    assert F('1.75')+F('1.25')*F('.18')+F('.36')*F('.18')/F('3.4') < F('1.995')
    assert (F('3.4')/(B*F('.18')))**2 > 19

    def sigma_factor(u, log_bound):
        # log(u/2) < log_bound
        assert exp_lower(log_bound) > u/2
        return 1-2*(log_bound+4/u-2/u**2-F(3,2))

    lo, hi = F('3.26'), F('5.32')
    assert hi < F('5.35772')
    assert sigma_factor(lo, F('.49')) > F('.93')
    assert sigma_factor(hi, F('.98')) > F('.67')
    assert F('.93')*lo**2 / hi**2 > F('.34')
    assert 2/hi*(1-(1-2/hi)**2 / F('.67')) > F('.15')
    assert F('.12')*F('.15')*F('.34') > F('.006')
    # Factor two for the disjoint choices of the quadratic.
    gain = 2*19*F('.006')*F(56,10**9)
    assert gain - F(9,10**9) > F(3,10**9)


def mass():
    """Lower Riemann sum in units 10^(-54), for one sign."""
    rows = {0: [UNIT] + [0]*CAP}
    total = 0
    for i in range(1, 16):
        growing = 636 if i%2 else 536
        next_rows = {}
        running = [0]*(CAP+1)
        k = 0
        for j in range(440, 1100):
            # Previous bin k is compatible if k+1-SCALE <= j.
            while k <= j+SCALE-1:
                if k in rows:
                    running = list(map(int.__add__, running, rows[k]))
                k += 1
            v = j+1
            score = SCORE*(12*SCALE*v**3 + 6*SCALE**2*v**2
                           + 4*SCALE**3*v + 3*SCALE**4)//(12*v**4)
            assert 0 < score < CAP
            # 1/v is a lower bound for log((j+1)/j).
            if j < 620 and i%2:
                total += sum(running[CAP-score:])//v
            if j >= growing and i < 15:
                new = [0]*score
                new.extend(w//v for w in running[:CAP-score])
                new.append(sum(running[CAP-score:])//v)
                assert len(new) == CAP+1
                next_rows[j] = new
        rows = next_rows
        if i%2:
            print("Depth", i, "cumulative lower numerator", total)
    return total


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O. The checks use assertions.")
    verify_constants()
    t = mass()
    assert t == 56217458485643424208257477638265140866337720927
    assert t*10**9 > 56*UNIT
    print("Denominator", UNIT)
    print("OK. One-sign mass > 5.6e-8. Net limiting gain > 3e-9 * F_2(3.26).")
