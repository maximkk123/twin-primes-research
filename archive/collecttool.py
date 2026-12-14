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
