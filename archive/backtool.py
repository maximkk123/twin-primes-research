from collections import Counter
from math import gcd
def back(t,x,R,lim=100000):
    S={x}
    largest=1
    for r in range(1,R+1):
        m=(t-r)**2-1
        ns=set()
        for a in S:
            g=gcd(a,m)
            if gcd(a+1,m)==1: ns.add(a+1)
            if g>1:
                if g>10000:
                    from math import isqrt
                    ds=[j for j in range(1,isqrt(g)+1) if g%j==0]
                    ds+= [g//j for j in ds]
                else: ds= range(2,g+1)
                for d in ds:
                    if g%d==0 and gcd(a//d + 1,m//d)==1: ns.add(a+d)
        S=ns
        if not S: return r,largest
        largest=max(largest,len(S))
        if len(S)>lim: return R+1,largest
    return R+1,largest
