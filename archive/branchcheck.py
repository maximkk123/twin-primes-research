from math import gcd,isqrt
from collections import Counter
import sys
def ds(m):
    while m % 2 == 0:m//=2
    if m==1:return (1,)
    if m in memo:return memo[m]
    y=[]
    for j in range(1,isqrt(m)+1,2):
        if m%j==0:
            y.append(j)
            if j*j!=m:y.append(m//j)
    memo[m]=tuple(y)
    return y
memo={}
def levels(t,x):
    states={x}; maxa=x; one=t; ss=0
    for j in range(t-1,1,-1):
        m=j*j-1
        ns={a+d for a in states for d in ds(gcd(a,m)) if gcd(a+d,m)==d}
        if not ns:return (0,0,one,ss,maxa)
        one=j;ss+=len(ns);maxa=max(maxa,max(ns));states=ns
    return (len(states),max(states),one,ss,maxa)
def check(N,H=2):
    out=[]
    for t in range(3,N+1):
        B=t*t-1;m=B
        while m%2==0:m//=2
        for d in ds(m):
            for h in range(1,H+1):
                x=h*d
                if N//20<=x<=2*N and (x+t)%2==0 and gcd(x,B)==d:out.append((*levels(t,x),t,x))
    print(N,len(out),sum(j[0]>0 for j in out),sum(j[3] for j in out),sum(j[0] for j in out),max(out),max(j[4] for j in out),flush=True)
for k in range(5,16):
    check(2**k)
