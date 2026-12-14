from math import gcd,lcm
from collecttool import bj
from collections import Counter
def factor(x):
    p=3
    while p*p<=x:
        if x%p==0:
            pe=1
            while x%p==0:
                x//=p;pe*=p
            yield p,pe
        p+=2
    if x>1:yield x,x
def solve(events,n,keep=False):
    pres={}
    vertices=[]
    for k,d,h,b,s in events:
        C=n*(n+1)-s
        factors=[]
        for p,q in factor(d):
            r=1 if (C-1)%q==0 else -1
            assert (C-r)%q==0
            factors.append((p,q,r))
            if p not in pres:pres[p]=[0,set()]
            pres[p][0]=max(pres[p][0],q);pres[p][1].add(r)
        vertices.append(factors)
    graph={p:[] for p in pres}
    pin=set()
    for p,(q,z) in pres.items():
        if len(z)==2:pin.add(p)
    for v in vertices:
        p,o,r=v[0]
        for t,q,s in v[1:]:
            graph[p].append((t,r*s));graph[t].append((p,r*s))
    assignment={}
    for p in list(pin)+list(pres):
        if p in assignment:continue
        queue=[(p,1)]
        while queue:
            t,r=queue.pop()
            if t in pin and r<0: return None
            if t in assignment:
                if assignment[t]!=r:return None
            else:
                assignment[t]=r
                for l,q in graph[t]:
                    queue.append((l,q*r))
    A=0;M=1
    for p,t in assignment.items():
        q,z=pres[p];r=0 if t>0 else 2*next(iter(z))
        A+=M*((r-A)*pow(M,-1,q)%q)
        M*=q
    if keep:return (A,M,vertices,assignment)
    return (A,M)
def run():
    cnt=Counter();examples={}
    for n in range(2,5001):
        E=list(bj(n))
        if not E:continue
        c=sum(1 for k,d,h,b,s in E if (n+k-1)%d and (n+k+1)%d)
        sol=solve(E,n)
        t=(bool(c),bool(sol))
        cnt[t]+=1
        if t not in examples:
            examples[t]=n
            print(t,n,E,solve(E,n,True))
        if sol:
            A,M=sol
            k,d,h,b,s=E[0]
            x=(n*(n+1)-d+1-A)%M
            assert x!=1,(n,sol,E)
            assert sum(d-1 for k,d,h,b,s in E[1:])<=x,(n,sol,E)
    print(cnt)
if __name__=="__main__":run()
