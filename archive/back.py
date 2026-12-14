from collections import Counter
from math import gcd
def back(t,x,R,lim=100000):
    S={x}
    largest=1
    for r in range(1,R+1):
        m=(t-r)**2-1
        ns=set()
        for a in S:
            if gcd(a+1,m)!=1: continue
            g=gcd(a,m)
            ns.add(a+1)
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
for h,b in [(1,1),(1,3),(1,5),(2,3),(2,8),(3,5),(4,5),(1,8),(1,9),(1,11),(1,15),(1,24),(1,7),(2,5),(1,4),(1,2),(4,8),(5,7)]:
    z=[]
    for t in range(1000,13000):
        if (t*t-1)%b!=0:continue
        d=(t*t-1)//b
        if (h*d+t)%2 or gcd(h,b)>1:continue
        if gcd(b,h)!=1:continue
        z.append(back(t,d*h,1000))
        if len(z)>=450:break
    print(h,b,len(z),[sum(r>k for r,l in z) for k in [1,2,3,5,10,20,50,100,200,500,999]],max(z,default=None),max([l for r,l in z],default=0),flush=True)
