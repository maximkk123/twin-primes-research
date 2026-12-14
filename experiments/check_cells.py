"""Checks for Sections 10 and 11. Python 3.10+ with the standard library."""
from fractions import Fraction as R
from math import gcd, isqrt, log, expm1, isclose
from itertools import combinations

def check_constants():
    # log(x)<L if a positive partial sum of the series for exp(L) exceeds x.
    def above(x,L):
        y=s=R(1)
        for i in range(1,21):
            y=y*L/i
            s+=y
        assert s>x
        return L
    a=above(2,R(694,1000))
    b=above(6,R(1792,1000))
    c=above(R(243,43),R(1732,1000))
    assert 1/(a*c)>R(83,100)
    z5=1/(a*b)+(R(19,20)-R(2,5))*25/(6*b*b)
    z3=1/(2*a*a)+1/(6*a*a)+(R(17,60)-R(4,21))*49/(8*(3*a)**2)
    assert min(z3,z5)>R(151,100)
    assert 6*R(83,100)/R(22,7)**2>R(1,2)
    assert R(9,2)*(4*R(1,2)**2+2*R(1,4)**2)/R(22,7)**2>R(1,2)
    print("rational lower bounds",float(z3),float(z5),float(1/(a*c)))

def coefficient_tests():
    # Numerical check of the analytic identity. See the text for its proof.
    def F(t): return 1. if abs(t)<1.e-14 else t/expm1(t)
    def D(t): return F(t)*F(-t)
    cnt=0
    for Q in range(1,52):
        for P in range(1,44):
            for r in list(range(max(P,Q),73))+[(Q+1)*(P+1)+v for v in range(-2,3)]:
                x,y,z=map(lambda a:log(a+1),(Q,P,r))
                B=F(-x)*F(-y)*F(z)/F(z-x-y)
                dm=R(1,Q*r)+R(1,r*P)+R(1,r)-R(1,Q*P)
                dw=1/(x*z)+1/(y*z)-1/(x*y)
                assert isclose(B*dw,float(dm),rel_tol=1.e-10,abs_tol=1.e-14)
                assert D(z)-1.e-12<=B<=D(max(x,y))+1.e-12
                assert F(z)*F(-y)<=D(z)+1.e-12
                cnt+=1
    print("coefficient tests",cnt)

def attain(q,cut):
    # Enumerate the tree up to log(cut) using exact integer arithmetic.
    seq=[(q-1,q,1,1,1,0,0,1)]
    found=set()
    lost=R(0)
    while seq:
        a,Q,b,P,u,v,s,t=seq.pop()
        assert b*Q-a*P==1
        r=Q*P+Q+P
        if r+1>cut:
            lost+=R(1,Q*P)
            continue
        i,j=u+s,v+t
        assert gcd(i,j)==1 and (q+1)**i*2**j==r+1 and (i,j) not in found
        found.add((i,j))
        m=(b*r-1)//P
        assert (m-1)*Q-a*r==1 and b*r-m*P==1
        seq.extend([(a,Q,m-1,r,u,v,i,j),(m,r,b,P,i,j,s,t)])
    assert found=={(i,j) for i in range(1,cut.bit_length())
                     for j in range(1,cut.bit_length()) if (q+1)**i*2**j<=cut and gcd(i,j)==1}
    widths=R(1,q)+sum((R(1,(q+1)**i*2**j-1) for i,j in found),R(0))
    assert widths+lost==R(2,q) and lost<=R(4*(len(found)+1),cut)
    return len(found)

def rectangle_tests():
    # All products of unordered pairs in [n,n+floor(sqrt(n-1))].
    cnt=0
    for n in list(range(2,530))+list(range(982,4000,23)):
        X=list(range(n,n+isqrt(n-1)+1))
        products={x*y for x in X for y in X if x<=y}
        assert len(products)==len(X)*(len(X)+1)//2
        cnt+=len(products)
    print("distinct products",cnt)

def clocks():
    steps=big=0
    for n in range(2,2401):
        a=n*n-1
        K=isqrt(n-1)
        seen=set()
        for k in range(1,K+1):
            t=n+k
            d=gcd(a,t*t-1)
            q,m=(t*t-1)//d,a//d
            assert 0<m<q and gcd(m,q)==1
            if t%2:assert m%2==1 and q%8==0
            else:assert m%2==0 and q%2==1
            parts=[gcd(d,t-1),gcd(d,t+1)]
            assert parts[0]*parts[1]==d
            for b in parts:
                fac=[]
                z=3
                while z*z<=b:
                    if b%z==0:
                        fac.append(z)
                        while b%z==0:b//=z
                    z+=2
                if b>1:fac.append(b)
                for p,r in combinations(fac,2):
                    if p*r>K+2:
                        assert (p,r) not in seen
                        seen.add((p,r))
                        big+=1
            steps+=1
            a-=d
            if not a:break
    print("steps and unique large pairs",steps,big)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    check_constants()
    coefficient_tests()
    count=sum(attain(q,2**m) for q in range(3,28) for m in (11,23,49,80))
    print("exact insertions",count)
    rectangle_tests()
    clocks()
    print("OK")
