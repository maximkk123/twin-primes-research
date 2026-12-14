"""Integer checks for the two neighbors in Section 8. Requires check_linear.py."""
from fractions import Fraction as Q
from math import comb, factorial
from check_linear import table, ceil_div


def subset_bound(P, K, R, F, Jlo, delta, sigma, sH, k, m, alpha, t):
    """Upper bound for the moment H. The grid has denominator P."""
    h, a = int(P*delta), int(P*alpha)
    assert h>0 and h==P*delta and a==P*alpha and alpha>Q(2*m,k)
    total = Q(999,1000)-t*delta
    assert total-alpha-Q(m,P)>0
    assert R*t==int(R*t) and R*sH==int(R*sH)
    # Sums of 1/(i_1...i_j) over ordered indices >= h with prescribed sum.
    w=[0]*a
    w[0]=K
    for b in range(1,m+1):
        ps=0
        nxt=[0]*a
        for j in range(h,a):
            ps+=w[j-h]
            nxt[j]=ceil_div(ps*b,j)
        w=nxt
    # F(s)/C1, using the worst (right) endpoint of the sum interval for U.
    z = (total*P).numerator
    assert z==total*P
    A, B = sigma.numerator, sigma.denominator
    accum = 0
    for j in range(h*m,a):
        idx=min(63*R//10,R*(z-j-m)*B//(P*A))
        assert idx>=1
        accum+=w[j]*(a-j)*F[idx]
    t0=int(R*t)
    s0=int(R*sH)
    # E=F(t)/F(sH) <= (F[t0]/K) / (Jlo[s0]*R/(K*s0))
    num=accum*F[t0]*s0*k
    den=K*Jlo[s0]*R*factorial(m)*comb(k,m)*(k*a-2*m*P)
    return ceil_div(num,den)


def lower_bound(M,R,K,F,f,a,sigma,T):
    h,A,C=int(sigma*M),int(a*M),int(Q(2003,1000)*M)
    assert sigma*M==h and a*M==A and 1000*C==2003*M and M%2==0
    assert Q(C,M)>2/Q(999,1000) and T<3-2/Q(999,1000)
    lim = 63*R//10
    main=f[min(lim,R*A//h)]*T.numerator//T.denominator
    price=0
    for i in range(h,M//2):
        price+=ceil_div(F[min(lim,R*(A-i-1)//(i+1))]*h*(M-2*i),M*i*i)
        price+=ceil_div(F[min(lim,R*(A-i-1)//h)],M)
    for i in range(M//2,M):
        price+=ceil_div(F[min(lim,R*(A-i-1)//h)]*(M-i),M*i)
    corr=0
    D=C-h
    for j in range(h,M//2):
        for i in range(j+2,min(A-j-2*h-2,M-j-2)):
            d=min(i,M-i-1)-j-1
            if d<=0:continue
            u=A-i-j-2
            idx=min(lim,R*u//h)
            idt=min(lim,R*u//(j+1))
            p=min(d*D,h*(i+j))
            contribution=f[idx]*p*(j+1)+f[idt]*(d*D-p)*h
            corr+=contribution//(D*M*(j+1)*(i+1)*(j+1))
    print("base, deductions, correction",main,price,corr,flush=True)
    return main-price+corr


def verify(P=100000,R=40000):
    K=10**18
    Q0=Q(999,1000)
    T=Q(99799,100000)
    f0,F,_,J=table(R,K,Q(0))
    data=[
        (106700,1600,30,54,6690,13,15,6,975,46,6000),
        (108200,2503, 2,62,8184, 2,23,10,980,52,20000),
        (105650,1600,10,57,5640, 6,19,8,980,46,6000),
        (106025,1700,45,51,6015,28,16,7,972,43,8000),
    ]
    for row,(aa,ss,d,h,r,l,k,m,al,t,M0) in enumerate(data):
        a,sigma,delta,sH,rr=Q(aa,100000),Q(ss,10000),Q(d,10000),Q(h,10),Q(r,100000)
        assert Q0*(a-1)>rr and Q0*a-rr<Q(9991,10000)
        assert rr+delta*sH+Q(32,100000)<Q(6245 if row==2 else 8345,100000)
        assert a<1+sigma and Q0*(a-1)/2>delta and sigma*Q0>Q(1598,10000)
        assert sigma*Q0>Q([1598,2500,1598,1698][row],10000)
        idx=int(R*sH)
        loss=Q(l,10000)
        print("upper bound on the loss",1-Q(f0[idx],F[idx]),flush=True)
        assert 1-Q(f0[idx],F[idx])<loss
        f=[max(0,f0[i]-ceil_div(F[i]*l,10000)) for i in range(len(f0))]
        lower=lower_bound(M0,R,K,F,f,a,sigma,T)
        upper=subset_bound(P,K,R,F,J,delta,sigma*Q0,sH,k,m,Q(al,1000),Q(t,10))
        print("lower, upper, difference",lower,upper,lower-upper,flush=True)
        assert lower>upper

if __name__=="__main__":
    verify()
