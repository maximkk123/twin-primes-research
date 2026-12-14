"""Rigorous lower bound for the linear sieve weight using integers only."""
from fractions import Fraction as Q


def ceil_div(x, y):
    return -(-x // y)

def table(R, K, loss, length=7):
    """Function tables normalized by division by 2 exp(gamma)."""
    d = R*length+1
    flo, fhi, Flo, Fhi = [0]*d, [0]*d, [K]*d, [K]*d
    for i in range(2*R+1, d):
        j = i-R
        flo[i] = flo[i-1]+Flo[j]//j
        fhi[i] = fhi[i-1]+ceil_div(Fhi[j-1], j-1)
        Flo[i] = Flo[i-1]+flo[j-1]//(j-1)
        Fhi[i] = Fhi[i-1]+ceil_div(fhi[j], j)
    assert all(Flo[i-1] > fhi[i] for i in range(1,63*R//10+1))
    for i in range(1, d):
        flo[i] = max(0, (flo[i]*loss.denominator-Fhi[i]*loss.numerator)*R//(loss.denominator*i))
        Fhi[i] = ceil_div(Fhi[i]*(loss.denominator+loss.numerator)*R, loss.denominator*i)
    return flo,Fhi,fhi,Flo

def compute(m=4000, R=20000, K=10**15, a=Q(1061,1000), sigma=Q(17,100),
            T=Q(9979,10000), loss=Q(1,5000)):
    h,A = int(sigma*m),int(a*m)
    assert h==sigma*m and A==a*m and m%2==0 and 0<h<m//2 and m<A<=Q(63,10)*h
    assert a<1+sigma and R*(A-m)//h>0
    f,F,_,_ = table(R,K,loss)
    main = f[R*A//h]*T.numerator//T.denominator
    correction = first = second = 0
    for i in range(h,m//2):
        for j in range(h+1,i+1):
            arg = R*(A-i-1-j)//j
            if arg<=2*R:
                break
            correction += f[arg]*h*(i-j)//(m*i*j*j)
        first += ceil_div(F[R*(A-i-1)//(i+1)]*h*(m-2*i),m*i*i)
        first += ceil_div(F[R*(A-i-1)//h],m)
    for i in range(m//2,m):
        second += ceil_div(F[R*(A-i-1)//h]*(m-i),m*i)
    margin = main+correction-first-second
    print('K, main, correction, first, second, margin =',K,main,correction,first,second,margin)
    return Q(margin,K)

def check():
    R,K = 40000,10**18
    f,F,_,_ = table(R,K,Q(0))
    assert Q(9979,10000) < 3-2/Q(999,1000)
    mlim, rlim, clim = Q(9991,10000),Q(8345,100000),Q(32,100000)
    kappa, mult, target = Q(5,100000),Q(1,10**6),Q(999998,10**6)
    minorR = Q(6245,100000)
    def plain(R):
        return max(1+mlim, 1+mlim*Q(3,4)+3*R)/2
    assert plain(rlim)+mult < target
    assert plain(minorR+kappa)+mult+2*kappa < target
    assert max(Q(2)-kappa, 1+mlim, 1+mlim*Q(7,8)+2*minorR, 1+mlim*Q(3,4)+3*minorR)/2+mult < target
    data = [(10615,170,15,6134,250,54),(10820,251,2,8184,5000,62),(10610,170,2,6084,5000,62)]
    for aa,s0,l,r0,t,u in data:
        a,sigma,loss = Q(aa,10000), Q(s0,1000),Q(l,10000)
        r,delta,sH = Q(r0,100000),Q(1,t),Q(u,10)
        assert Q(999,1000)*a-r < mlim
        assert Q(999,1000)*(a-1) > r
        assert r+delta*sH+clim < (minorR if aa==10610 else rlim)
        assert a-sigma < Q(9,10)
        assert Q(999,1000)*sigma > (Q(1698,10000) if s0==170 else Q(1,4))
        i = R*sH
        assert i.denominator==1
        ratio = 1-Q(f[int(i)],F[int(i)])
        print('sH, bound for 1-f/F, loss =',sH,ratio,loss)
        assert ratio < loss
        result=compute(8000,R,K,a,sigma,loss=loss)
        assert result>Q(17,100000)
    print('OK')

if __name__ == '__main__':
    check()
