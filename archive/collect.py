from math import gcd,isqrt
from collections import Counter
def bj(n):
    k=1; j=1; a=n*n-1
    while a>0:
        t=n+k
        d=gcd(a,t*t-1)
        if d>1:
            yield k,d,a//d,(t*t-1)//d,n*n-k-a
        a-=d; k+=1
        if d==1 and k-j>n:break
        if d>1:j=k
bj.__globals__['j']=1
def run(N):
    hits={}
    for n in range(2,N+1):
        for k,d,h,b,S in bj(n):
            key=h,b
            if h<100 and b<100 and key not in hits: hits[key]=[]
            if h<100 and b<100:hits[key].append((n,k,d,S))
    for k,l in sorted(hits.items(),key=lambda x: sum(x[0]))[:50]:
        print(k,len(l),l[-2:])
run(3500)
