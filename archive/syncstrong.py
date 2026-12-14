from math import gcd,isqrt
from collections import Counter
def factor(n):
    p=3
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=2
    if n>1:yield n
def orbit(m,t0,pr=None,limit=500):
    if pr is None:pr=list(factor(m))
    t=t0;f=0
    z=[]
    while True:
        c=t-f
        w=gcd(c*c-1,m)
        if w==1:return z
        r=min(-f%p for p in pr if w%p==0)
        t+=r;f+=r
        d=gcd(f,w)
        z.append((f,t,d))
        if f+d>=m or len(z)>limit:return z
        f+=d;t+=1
def run(mx,exact=False):
    rec=0;worst=0
    table=[]
    for m in range(3,mx,2):
        ps=list(factor(m))
        if len(ps)<=1:continue
        for t in range(m):
            d=gcd(t*t-1,m)
            if d in (1,m):continue
            z=orbit(m,t,ps)
            f,k,l=z[-1];tot=f+l
            if tot>=m:raise ValueError((m,t,z))
            w=tot/m;s=tot-(k-t+1)
            if w>rec or s/m>worst or tot>m//2:
                worst=max(worst,s/m);rec=max(rec,w)
                table.append((m,t,tot,w,s/m,z))
    print(len(table),rec,worst)
    for h in table[:25]+table[-10:]:print(h)
if __name__=="__main__":run(3000)
