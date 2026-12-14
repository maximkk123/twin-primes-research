"""Sections 40 and 41. Exact checks for the modular differencing and sieve.

Run: python check_vdc.py
Uses only the standard library. The analytic estimates and the infinitude of
twins are not consequences of the finite checks. The DHR constant is external.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, permutations, combinations_with_replacement
from math import comb, factorial, gcd, prod


def parameters():
    maximum = F('1.004')
    cap = F('.235')
    gain = F('.00048')
    assert maximum < 9 * cap / 2
    for i in range(1,9):
        assert (F('.498')/2 - min(cap, maximum/i)) / (2**i) > gain
        assert F('.498') / 2**(i+2) > gain
    assert 2*F('.502') == maximum
    assert 2*F('1.000239') - gain == F('1.999998')
    assert F('.999')/2 > F('.499') > F('.498')
    assert F('.499') + cap < F('.8')
    assert F('1.000239') - F('.499') < F('.502')
    assert F('.234442') * F('4.26646') < F('1.000238')
    assert F('.2344') * F('4.267') < F('1.000238')
    print("Rational comparisons passed.")


def common_factor_parameters():
    level = F('1.00177')
    gain = F('.00356')
    low = F('.9999')
    cap = F('.235')
    rest = F('.501')
    small = F('.002')
    u = low / 4
    assert F('.2348') * F('4.26646') < level
    assert level/2 < F('.54') and F('.54')+cap <= F('.78')
    assert low - F('.78') >= F('.219') and level/2 < rest
    assert rest < 5*cap/2 and rest < 3*(cap-small)
    assert rest+cap < F('1.004')
    assert u == F('.249975')
    # Descending upper bounds for the duplicated list of weights.
    for i, x in enumerate([cap,cap,rest/3,rest/3,rest/4],1):
        assert (u-x)/2**i > gain
    assert (low-2*cap-small)/2 == F('.26395')
    assert (F('.26395')-cap)/8 > gain
    assert u/2**6 > gain
    assert 1+level-small == F('1.99977') < 2*level-gain == F('1.99998')
    for c in range(1,21):
        for v in range(1,151):
            for w in range(1,151):
                assert gcd(c*v,c*w)==c*gcd(v,w)
                assert gcd(c*v,c*w)*v*w*c == gcd(v,w)*(c*v)*(c*w)
    print("Fixed common factors: exponent margins and diagonal passed.")


def pole_residues():
    tested = collisions = 0
    for p in (2,3,5,7,11,13,17,19):
        # The coefficient vector is symmetric in the shifts.
        for b in range(min(p-1,8 if p<=13 else 4)+1):
            for shifts in combinations_with_replacement(range(1,p),b):
                coef=[0]*p
                coef[0]=1
                for d in shifts:
                    coef=[(coef[(i-d)%p]-coef[i])%p for i in range(p)]
                # Hasse derivatives at 1 in the group algebra.
                for j in range(b):
                    assert sum(comb(i,j)*c for i,c in enumerate(coef))%p==0
                assert sum(comb(i,b)*c for i,c in enumerate(coef))%p == prod(shifts)%p
                assert any(coef)
                tested+=1
                collisions+=sum(c!=0 for c in coef) < 2**b
    # At p=b one may indeed have zero for all coefficients modulo p.
    for p in (3,5,7):
        a=[1]+[0]*(p-1)
        for _ in range(p):
            a=[(a[i-1]-a[i])%p for i in range(p)]
        assert not any(a)
    print("Shift multisets:",tested, "with fewer than 2^b poles:",collisions)


def subsets(items):
    for bits in range(1<<len(items)):
        yield tuple(x for j,x in enumerate(items) if bits>>j&1)


def regroup():
    bins=((5,7),(11,13),(17,19,23))
    ps=sum(bins,())
    positions={p:j for j,group in enumerate(bins) for p in group}
    def kind(S):
        return tuple(sum(positions[p]==j for p in S) for j in range(len(bins)))
    base=next(S for S in subsets(ps) if prod(S)==1)
    assert not base
    for s in (0,2,6,8,14):
        weights=defaultdict(int)
        for n in range(3,164):
            w=(7*n*n+5*n+1)%19
            weights[tuple(p for p in ps if ((n*n+n-s)**2-1)%p==0)]+=w
        Z=sum(weights.values())
        g={p:F(sum(((n*n+n-s)**2-1)%p==0 for n in range(p)),p) for p in ps}
        gp={p:sum(g[l] for l in group)/len(group) for group in bins for p in group}
        assert sum(g.values())==sum(gp.values())
        images=defaultdict(int)
        for perms in product(*(permutations(a) for a in bins)):
            phi=dict(zip(ps,sum(perms,())))
            for S,w in weights.items():
                images[tuple(sorted(phi[p] for p in S))]+=w
        num=prod(factorial(len(group)) for group in bins)
        assert images[()]==num*weights[()] and sum(images.values())==num*Z
        records={}
        grouped=defaultdict(list)
        for T in subsets(ps):
            marked=set(T)
            A=sum(w for S,w in weights.items() if marked.issubset(S))
            Ap=F(sum(w for S,w in images.items() if marked.issubset(S)),num)
            B=prod(g[p] for p in T)
            Bp=prod(gp[p] for p in T)
            records[prod(T)]=(A,Ap,B,Bp)
            grouped[kind(T)].append(prod(T))
        for kind0,ids in grouped.items():
            assert len({records[d][1] for d in ids})==1
            assert len({records[d][3] for d in ids})==1
            assert sum(records[d][0]-records[d][1] for d in ids)==0
        # The stronger exact triangle inequality before estimating the
        # collision error by the exponential generating function.
        for D in (2,11,36,95,500,7000,1000000000):
            left=right=F(0)
            for counts,ids in grouped.items():
                if min(ids)>=D:continue
                weight=4**sum(counts)
                left+=weight*sum(abs(records[d][1]-Z*records[d][3]) for d in ids if d<D)
                right+=weight*(abs(sum(records[d][0]-Z*records[d][2] for d in ids))
                               +Z*abs(sum(records[d][2]-records[d][3] for d in ids)))
            assert left<=right
    print("All 5 grouped sieve examples, 128 divisors, 7 cutoffs: OK.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parameters()
    common_factor_parameters()
    pole_residues()
    regroup()
