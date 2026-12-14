from math import gcd,isqrt
from collections import Counter
def factors(m):
    l=[]
    for d in range(1,isqrt(m)+1):
        if m%d==0: l.append(d);l.append(m//d)
    return list(set(l))
def pr(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def ancestor(P,lim=100000):
    if pr(P-1) and pr(P+1):return (0,0,0,[],[])
    S={0}
    H, tot = 1,0
    best,short = None,[]
    for t in range(P-1,2,-1):
        m=t*t-1
        ns=set()
        c=(t-1)**2-1
        for a in S:
            g=gcd(a,m)
            for d in factors(g):
                if d%2==1 and gcd(a//d + 1,m//d)==1 and a+d<=c:ns.add(a+d)
        S=ns
        if not S:return t,H,tot,best,short
        tot+=len(S)
        H=max(H,len(S))
        u=(c-max(S),t,max(S))
        if not best or best>u:best=u
        if P-t>5 and max(S)<3*t:short.append((t,min(S),max(S)))
        if len(S)>lim: return t,H,tot,best,short
    return t,H,tot,best,short
def test(R):
    table=[]
    for P in range(6,R+1,2):
        t,H,tot,best,short=ancestor(P)
        if not t: continue
        table.append((P,t,H,tot,best,short[-2:]))
    for k in [10,20,50,100,200,500,R]:
        print('trials', k, sum(P-t>=k for P,t,*_ in table))
    print('deepest',sorted(table,key=lambda w:w[1]/w[0])[:16])
    print('largest',sorted(table,key=lambda w:-w[2])[:10])
    print('nearest',sorted(table,key=lambda w:w[4][0] if w[4] else 10**10)[:16])
if __name__=="__main__":
    test(8000)
