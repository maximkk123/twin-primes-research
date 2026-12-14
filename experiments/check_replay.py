"""Integer checks for two transitions, resultants and linear forms.

Requires Python 3.10+, the standard library and check_twin.py.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations
from math import gcd,isqrt,prod
from check_twin import chain,require,stopped,prime

def resultant(row1,row2):
    a,b,c=row1
    d,e,f=row2
    return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)

def determinant(row1,row2):
    rows=[row1+(0,), (0,)+row1,row2+(0,), (0,)+row2]
    total=0
    for p in permutations(range(4)):
        parity=sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        total+=(-1)**parity*prod(rows[i][p[i]] for i in range(4))
    return total

def near_ratio(hb,Q):
    # The identity can be checked without minimizing |q sqrt(hb)-a|.
    # Test several small denominators.
    for q in range(1,min(Q,5)+1):
        for a in range(isqrt(hb*q*q),isqrt(hb*q*q)+2):
            if a and gcd(a,q)==1:
                yield a,q

def verify_pair(n,left,right,totals):
    k0,D,s,_,_=left
    k,d,spent,h,b=right
    u=spent-s-D+1
    require(k>k0 and u>=0 and u%2==s%2==0)
    t=n+k
    l,r=divmod(t,b)
    hb=h*b
    rc=h*((r*r-1)//b)+r
    mid=2*h*r+b
    center=hb*l*l+mid*l+rc
    require(center==n*(n+1)-spent and (r*r-1)%b==0)
    require(gcd(hb,mid)<=2,n,left,right)
    require((center-1)*b==(t-1)*(h*(t+1)+b))
    require((center+1)*b==(t+1)*(h*(t-1)+b))
    require(b!=2*h)
    require(((k-k0)**2*h+b*(u+k-k0-1))**2%
            D==(2*(k-k0)*h)**2%D)
    totals['pairs']+=1
    if not prime(D):
        totals['first composite']+=1
        if all((n*(n+1)-s-sig)%D for sig in (-1,1)):
            totals['first mixed']+=1
    Z=D+s+u+2
    qmax=max(1,isqrt((4*n*n)//(b*Z)))
    for a,q in near_ratio(hb,qmax):
        offset=q*n-a*l
        res=1
        for sign in (-1,1):
            P=n*n+n-s-sign
            R=center+u-1-sign
            require(P-R==D)
            fv=(a*a,a*(2*offset+q),offset**2+q*offset-q*q*(s+sign))
            rv=(hb,mid,rc+u-1-sign)
            require(fv[0]*l*l+fv[1]*l+fv[2]==q*q*P)
            require(rv[0]*l*l+rv[1]*l+rv[2]==R)
            require((fv[0],fv[1])!=(q*q*rv[0],q*q*rv[1]))
            T=resultant(fv,rv)
            if totals['determinants']<3000:
                require(T==determinant(fv,rv))
                totals['determinants']+=1
            require(T%gcd(P,D)==0)
            res*=T
            if T==0:
                disc=4*(s+sign)+1
                require(disc%8==5)
                require(a*mid==hb*(2*offset+q))
                require(a*a*(mid**2-4*rv[0]*rv[2])==(hb*q)**2*disc)
                require(2*a%hb==0 and a*a>hb*q*q)
                require(2*hb*abs(disc)*D>=P)
                totals['zero']+=1
            totals['resultants']+=1
        require(res%D==0,n,left,right,a,q)

def budgets(n,events,loss,totals):
    tests=sorted({0,1,2,6,isqrt(n),n//2,n})
    for x in tests:
        E=stopped(events,x)
        crossed=next((d for k,d,s,h,b in events if s<=x<s+d-1),0)
        require(E<=x+crossed)
        for y in tests:
            second=stopped(events,E+y)
            ev=next((d for k,d,s,h,b in events if s<=E+y<s+d-1),0)
            require(E<=second<=loss and second<=E+y+ev)
            require((second==loss or ev>1) and (E==loss or crossed>1))
            require(crossed>8*n or second<=10*n+ev)
            totals['budgets']+=1
        W=stopped(events,E+x)
        first=second=0
        for k,d,s,h,b in events:
            if d-1>first:
                first,second=d-1,first
            else:
                second=max(second,d-1)
            end=s+d-1
            if end-first<=x:
                require(end<=W,n,x,end,first)
            if end-first-second<=x:
                require(end<=W+x,n,x,end,first,second)
            totals['blocks']+=1

def checks(limit):
    ct=Counter()
    for n in range(2,limit+1):
        evs,loss,P,g=chain(n)
        budgets(n,evs,loss,ct)
        # Include nonconsecutive subtractions and all sizes of the second GCD.
        for j,right in enumerate(evs):
            if j:
                for i in {0,j//2,j-1}:
                    verify_pair(n,evs[i],right,ct)
        last=0
        for k,d,s,h,b in evs:
            gap=k-last
            require(all(((n*n+n-s)**2-1)%p for p in range(3,gap,2) if prime(p)))
            last=k
            ct['gaps']+=1
    print(dict(sorted(ct.items())))
    require(ct['first mixed']>0 and ct['resultants']>0)
    print('OK')
if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('--limit',type=int,default=1250)
    checks(args.parse_args().limit)
