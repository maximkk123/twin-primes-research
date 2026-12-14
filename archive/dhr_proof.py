"""Rational bounds for the sieve functions in dimension two.

We use formulas (6) to (8) of Booker and Browning.
Their table gives 5.35772 < alpha_2 < 5.35773 and
4.26645 < beta_2 < 4.26646. All rounding is outward.
"""
from fractions import Fraction as Q
from math import factorial


def floor_num(q):
    return q.numerator // q.denominator


def ceil_num(q):
    return -floor_num(-q)


def bracket_const():
    """Enclose A = 8 exp(2 gamma) using the harmonic sum H_n."""
    n = 200000
    base = 10**15
    h = Q(sum(base // k for k in range(1,n+1)),base)
    # gamma in [H_n - log(n) - 1/n, H_n - log(n)].
    # exp(2 gamma) in [exp(2h-2/n), exp(2h+2n/base)] / n^2.
    low = 2*h-Q(2,n)
    high = 2*h+Q(2*n,base)
    def partial(x):
        return sum(x**j/factorial(j) for j in range(151))
    lower = partial(low)*8/(n*n)
    upper = (partial(high)+high**151/factorial(151)/(1-high/152))*8/(n*n)
    assert Q(25377,1000)<lower<=upper<Q(25378,1000)
    return Q(25377,1000),Q(25378,1000)


def bounds(scale=1000,v=Q(71,10),w=Q(3,2)):
    """Compute a lower bound for f(v) and an upper bound for the integral."""
    A0,A1=bracket_const()
    step=Q(1,scale)
    a=floor_num(Q(535772,100000)*scale)
    b=floor_num(Q(426645,100000)*scale)
    assert Q(a,scale) <= Q(535772,100000) < Q(535773,100000) <= Q(a+1,scale)
    assert Q(b,scale) <= Q(426645,100000) < Q(426646,100000) <= Q(b+1,scale)
    end=int(scale*v)
    assert scale*v == end and scale*w==int(scale*w)
    T=10**14
    def down(x):return Q(floor_num(T*x),T)
    def up(x):return Q(ceil_num(T*x),T)
    # G = sigma(u)/u^2, extended continuously to zero.
    G0=[down(1/A1)]*(2*scale+1)
    G1=[up(1/A0)]*(2*scale+1)
    for i in range(2*scale+1,a+1):
        left,right=(i-1)*step,i*step
        weight=1/left**2-1/right**2
        g0=G0[-1]-weight*(right-2)**2*G1[i-1-2*scale]
        g1=G1[-1]-weight*(left-2)**2*G0[i-2*scale]
        G0.append(down(g0))
        G1.append(up(g1))
        assert 0<G0[-1]<=G1[-1]
    # F0 <= F <= F1, f0 <= f <= f1 on the grid. We never use F(0).
    F0=[None]+[down(1/(G1[i]*(i*step)**2)) for i in range(1,a+1)]
    F1=[None]+[up(1/(G0[i]*(i*step)**2)) for i in range(1,a+1)]
    f0=[Q(0)]*(b+1)
    f1=[Q(0)]*(b+1)
    for i in range(b+1,end+1):
        l,r=(i-1)*step,i*step
        weight=r*r-l*l
        # F decreases. Integration begins inside the first cell.
        f0.append(Q(0) if i==b+1 else down((l*l*f0[-1]+weight*F0[i-scale])/(r*r)))
        f1.append(min(Q(1),up((l*l*f1[-1]+weight*F1[i-1-scale])/(r*r))))
        if i==a+1:
            # F is nonincreasing and u^2 F(u) nondecreasing on either side of alpha.
            F0.append(max(Q(1),down(l*l*F0[-1]/(r*r))))
            F1.append(F1[-1])
        elif i>a+1:
            F0.append(max(Q(1),down((l*l*F0[-1]+weight*f0[i-1-scale])/(r*r))))
            F1.append(up((l*l*F1[-1]+weight*f1[i-scale])/(r*r)))
        assert 0<=f0[i]<=f1[i]<=1 and 1<=F0[i]<=F1[i]
    # F decreases. The difference of reciprocals is nonnegative and increasing.
    area=Q(0)
    for i in range(int(w*scale)+1,end-scale+1):
        area+=up(2*step*F1[i-1]*(1/(v-i*step)-1/(v-w)))
    bound=4*v/(Q(999,1000)*(v-w))+area/f0[-1]
    return f0[-1],area,bound


if __name__=="__main__":
    for grid in (1000,2000):
        lower,upper,answer=bounds(grid)
        print(grid,lower,upper,answer)
        print(floor_num(10**6*lower),ceil_num(10**6*upper),ceil_num(10**6*answer))
