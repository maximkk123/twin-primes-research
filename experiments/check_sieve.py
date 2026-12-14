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


def bounds(scale,v,w):
    """Compute grid bounds from below for f and from above for F and the integral."""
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
    return f0,F1,area


level = Q(999,1000)

def points(v,w,u,lam):
    """All partition corners for a single factor."""
    b=v-w
    t=2*v/(level*b)
    m=floor_num(2*v/level)
    assert m<2*v/level<m+1
    r0,r1=1-u/b,1-1/b
    assert 0<lam<r0<r1
    for a in range(m+1):
        knots={k*r1+(a-k)*r0 for k in range(a+1)}
        knots.update(j-t for j in [4,5] if a*r0<=j-t<=a*r1)
        for s in sorted(knots):
            k=floor_num((s-a*r0)/(r1-r0))
            hs=[r1-lam]*k+[r0-lam]*(a-k)
            if k<a:
                hs[k]+=s-k*r1-(a-k)*r0
            x=sum(hs,Q(0))
            assert s==x+a*lam and all(r0-lam<=x0<=r1-lam for x0 in hs)
            e=(x*x-sum(h0*h0 for h0 in hs))/2
            yield s,x,e

def verify_weight(v,w,u,lam,c,d):
    t=2*v/(level*(v-w))
    T,B=5-t,4-t
    assert t<3 and d>=0 and c>0
    knots=list(points(v,w,u,lam))
    limit=None
    for s,x,ex in knots:
        for r,y,ey in knots:
            p=c*x*y-d*(ex*y+x*ey)
            rhs=min(max(s,T)+r-T,s+max(r,T)-T,max(s,B)+max(r,B)-T)
            if x*y:
                cmax=(rhs+d*(ex*y+x*ey))/(x*y)
                limit=cmax if limit is None else min(limit,cmax)
            assert p<=rhs,(s,x,ex,r,y,ey,p,rhs,limit,float(limit))
    return len(knots)**2,limit

def convolution(a,b):
    """Product of polynomials with integer coefficients."""
    res=[0]*(len(a)+len(b)-1)
    for i,ai in enumerate(a):
        for j,bj in enumerate(b):
            res[i+j]+=ai*bj
    return res

def multi_integrals(scale,q,v,w,u,lam,f0,F1):
    """Rectangle sums grouped by the sum of the indices."""
    assert scale%q==0 and q*u==int(q*u) and v-3*u>1
    step=scale//q
    b=v-w
    base=10**14
    def g(i):
        return ((1-lam)/Q(q+i,q)-1/b)*base/q
    l=[floor_num(g(i+1)) for i in range(int(q*(u-1)))]
    h=[ceil_num(g(i)) for i in range(int(q*(u-1)))]
    assert min(l)>0
    coeff2=convolution(l,l)
    coeff3=convolution(convolution(h,h),h)
    def value(coeff,k,phi):
        # Right endpoint of each cell in all k coordinates.
        return sum(a*phi[int(scale*v)-k*scale-(i+k)*step]
                   for i,a in enumerate(coeff))/base**k
    return value(coeff2,2,f0),value(coeff3,3,F1)

def first(scale=2000):
    v,w=Q(6936,1000),Q(3,2)
    t=2*v/(level*(v-w))
    assert level/v>Q(144,1000) and t<3
    f0,F1,I=bounds(scale,v,w)
    lower=f0[-1]
    bound=2*t+I/lower
    print("A, scale, floor(10^6*f), ceil(10^6*I), ceil(10^6*score):")
    print(scale,floor_num(10**6*lower),ceil_num(10**6*I),ceil_num(10**6*bound))
    assert bound<8
    return bound

def second(scale=2000,q=500,v=Q(93,10),w=Q(24,10),u=Q(27,10),
           lam=Q(44,100),c=Q(162,100),d=Q(23,100)):
    t=2*v/(level*(v-w))
    assert level/v>Q(107,1000) and t<3
    size,limit=verify_weight(v,w,u,lam,c,d)
    print("B, corners checked, floor(10^6*c_max):",size,floor_num(10**6*limit))
    f0,F1,I=bounds(scale,v,w)
    lower=f0[-1]
    a2,a3=multi_integrals(scale,q,v,w,u,lam,f0,F1)
    numerator=I-c*a2+d*a3
    assert numerator>0
    bound=t+numerator/lower
    print("scale, q, floor(10^6*f), ceil(10^6*I), floor(10^6*A2), "
          "ceil(10^6*A3), ceil(10^6*score):")
    print(scale,q,floor_num(10**6*lower),ceil_num(10**6*I),
          floor_num(10**6*a2),ceil_num(10**6*a3),ceil_num(10**6*bound))
    assert bound<5
    return bound

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O.")
    first()
    second()
    print("OK")
