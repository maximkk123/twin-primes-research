"""Checks of the LCM calculations in Sections 26 through 30.
Run in the directory containing check_twin.py and check_phases.py.
Requires Python 3.10+ and the standard library.
"""
from check_twin import chain,require
from check_phases import factor,tests,rho,active,enumerate_histories
from math import gcd,lcm,prod
from fractions import Fraction as F
from collections import Counter
import sys

def projected(m,b):
    # Phase modulo m. For each active prime take the shortest positive
    # distance to a fuel value divisible by that prime.
    ps=[p for p,v in factor(m)]
    k,s,L=0,0,1
    hist=[]
    seen=set()
    while True:
        t=b+k+1
        C=b*(b+1)-s
        a=C-t
        r=gcd(C*C-1,m)
        if r==1:
            require(k<=m*m and k+s<=m*(m+1))
            return hist if L==m else None
        state=(t%m,C%m)
        if state in seen:
            return False
        seen.add(state)
        g=min(1+a%p for p in ps if r%p==0)
        d=gcd(r,a-g+1)
        require(1<d and d%2==1 and g<=d)
        hist.append((k+g,d,s))
        k+=g
        s+=d-1
        L=lcm(L,d)

def weight(m,b,hist):
    s=sum(d-1 for k,d,u in hist)
    if s%3==1:return F(0)
    # Independent calculation. The low digits are fixed by b (mod m).
    # Above those digits exclude any extra factor in the exact GCD.
    powers=dict(factor(m))
    banned={p:set() for p in powers}
    start=1
    for end,d,u in hist:
        for i in range(start,end+1):
            target=d if i==end else 1
            g=gcd((b+i)**2-1,b*b-i-u,m)
            require(g==target)
            for p,pairs in tests(i,u):
                q=powers.get(p,1)
                for power,r in pairs:
                    if power>q and (r-b)%q==0:
                        banned.setdefault(p,set()).add(((r-b)//q)%p if q>1 else r%p)
        start=end+1
    a=1;v=1
    for p,rules in banned.items():
        val=p-rho(s,p)
        if p in powers:
            if active(s,p,b):return F(0)
            a*=p-len(rules)
            v*=powers[p]*val
        else:
            a*=val-sum(not active(s,p,x) for x in rules)
            v*=val
        if not a:return F(0)
    require(a>0 and v>0)
    return F(a,v)

def check_small():
    # Enumerate all possible LCMs up to loss 14. Each prime power belongs
    # to one subtraction. Here we also enumerate the sizes themselves.
    cap=14
    def moduli(rem,x=1):
        yield x
        for d in range(3,rem+2,2):
            yield from moduli(rem+1-d,lcm(x,d))
    ms=sorted(set(moduli(cap)))
    got=Counter()
    for m in ms:
        for b in range(m):
            h=projected(m,b)
            require(h is not False)
            if h is None:continue
            s=sum(d-1 for k,d,u in h)
            if s<=cap:got[len(h)+1,s]+=weight(m,b,h)
    ref=enumerate_histories(cap)[0]
    require(got==ref)
    require(len(ms)==16 and sum(ms)==460 and sum(v>0 for v in got.values())==10)
    print('small moduli, roots, terms',len(ms),sum(ms),sum(v>0 for v in got.values()),flush=True)
    
def check_models(B):
    maxk=(0,0,0);maxs=(0,0,0)
    occ=pos=0;ws=Counter();fs=Counter()
    for m in range(1,B+1,2):
        for b in range(m):
            h=projected(m,b)
            require(h is not False,m,b)
            if h is None:continue
            occ+=1
            k=h[-1][0] if h else 0
            s=sum(d-1 for k,d,u in h)
            maxk=max(maxk,(k,m,b));maxs=max(maxs,(s,m,b))
            wt=weight(m,b,h)
            if wt:
                pos+=1
                ws[s]+=wt;fs[m,s]+=wt
    require(all(x<=1 for x in ws.values()))
    if B==1000:
        require((occ,pos,len(ws),maxk,maxs)==(1942,829,104,(961,991,31),(996,997,692)))
    print('models, kept, positive, shifts, max k, max s',((B+1)//2)**2,occ,pos,len(ws),maxk,maxs,flush=True)
    return fs

def check_actual(A=1200):
    inputs=stops=passed=0
    for n in range(4,A+1):
        E,s,P,g=chain(n)
        L=1;k=0;loss=0
        for i in range(len(E)+1):
            z=gcd(L,(n*(n+1)-loss)**2-1)==1
            if z and L<=1000:
                x=projected(L,n%L)
                require(x==[(j,d,t) for j,d,t,_,_ in E[:i]])
                stops+=1
            if i==len(E):
                require(z and loss==s)
                if L<=1000:
                    require(weight(L,n%L,x)>0)
                    passed+=1
                break
            j,d,u,_,_=E[i]
            require(u==loss)
            loss+=d-1
            L=lcm(L,d)
            k=j
        inputs+=1
    print('inputs, projected stops, small total LCM',inputs,stops,passed,flush=True)
    if A==1200:require((inputs,stops,passed)==(1197,3522,225))

def compute(fs):
    from check_phases import factors,interval
    a=factors(set(s for m,s in fs),50000)
    for K in (10,30,50,100,200,500,1000):
        val=[sum((r*a[s][j] for (m,s),r in fs.items() if m<=K),F(0)) for j in (0,1)]
        print('M<=%d, sum/K0'%K,interval(*val),flush=True)
    return val

if __name__=='__main__':
    check_small()
    fs=check_models(1000)
    check_actual()
    if sys.argv[1:]==['--weights']:
        val=compute(fs)
        require(val[0]>F(3439488,1000000) and val[1]<F(3441638,1000000))
    else:
        require(not sys.argv[1:],'python check_lcm.py [--weights]')
    print('OK')
