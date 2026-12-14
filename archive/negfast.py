"""Enumerate rational ratios at a large jump when n is a multiple of the initial modulus."""
from math import gcd,isqrt
from collections import Counter
import sys
def roots_by_c(c,spf):
    # The only square roots of unity modulo odd prime powers are +1 and -1.
    m=1
    roots=[0]
    while c>1:
        p=spf[c]
        v=1
        while c%p==0:
            c//=p
            v*=p
        q=v*v
        local=[1,q-1]
        if p==2 and q>=8:local+=[q//2+1,q//2-1]
        inv=pow(m,-1,q)
        roots=[u+m*((w-u)*inv%q) for u in roots for w in local]
        m*=q
    return roots
def back(z,x,limit):
    cur={x}
    peak=1
    states=0
    for i in range(1,limit+1):
        m=(z+i)**2-1
        nxt=set()
        states+=len(cur)
        for a in cur:
            g=gcd(m,a)
            for u in range(1,isqrt(g)+1):
                if g%u:continue
                for d in (u,g//u):
                    if d%2 and gcd(a+d,m)==d:
                        nxt.add(a+d)
        if not nxt:return i,peak,states
        cur=nxt
        peak=max(peak,len(cur))
    raise RuntimeError((z,x,len(cur),max(cur),limit))
def cases(K,H,strict=False):
    a0=isqrt(H)
    top=(K+1 if strict else 2*K+3)*a0
    spf=list(range(top+1))
    for i in range(2,isqrt(top)+1):
        if spf[i]==i:
            for j in range(i*i,top+1,i):
                if spf[j]==j:spf[j]=i
    for c in range(2,top+1):
        if c%4==2:continue
        cc=c*c
        rs=roots_by_c(c,spf)
        for a in range((c+(K if strict else 2*K+2))//(K+1 if strict else 2*K+3),min(a0,c-1)+1):
            if a*c%2 or gcd(a,c)>1:continue
            aa=a*a
            # 2 a^2 z in [c(c-a), c(c-a+Ka)] 
            low=max(2,(c*(c-a)*(2 if strict else 1)+2*aa-1)//(2*aa))
            high=c*(c-a+K*a)//(2*aa)
            for b in rs:
                for z in range(low+(b-low)%cc,high+1,cc):
                    div=(z*z-1)//cc
                    if not div%2:continue
                    x=aa*div
                    assert (z-x)%2==0 and 1<x and c*c*div==z*z-1
                    yield a,c,z,x
def test(K,H,strict=False,lim=1500):
    st=[]
    tot=0
    for a,c,z,x in cases(K,H,strict):
        count,cm,states=back(z,x,lim)
        st.append((count,cm,a,c,z,x))
        tot+=states
    print(K,H,strict,len(st),tot,max(k[1] for k in st),max(k[4] for k in st),max(k[5] for k in st),sorted(st,reverse=True)[:5],flush=True)
if __name__=="__main__":
    for K,H in [(10,100),(30,100),(100,100),(300,300),(1000,1000)]:
        test(K,H)
