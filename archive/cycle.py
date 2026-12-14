from math import gcd,lcm
from collections import defaultdict,Counter
def cycles(M):
    def step(v):
        a=v
        for t in range(M):
            a-=gcd(a,t*t-1,M)
        return a%M, (v-a)//M
    c={}
    seen=set()
    for a in range(M):
        if a in seen:continue
        L=[];v=a;fuel=[]
        while v not in seen:
            L.append(v);seen.add(v)
            v,d=step(v);fuel.append(d)
        if v in L:
            u=L.index(v);w=L[u:];F=sum(fuel[u:])
            if F>len(w):
                c[(min(w),len(w))]=F
    return c
if __name__=="__main__":
    for m in list(range(3,60,2))+[3*5*7,3*5*7*11,3*5*7*13,3*5*7*17,3**2*5*7*11,3**2*5**2*7]:
        c=cycles(m)
        print(m,len(c),list(c.items())[:12],flush=True)
