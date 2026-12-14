from enum_trip import *
from math import gcd
from time import perf_counter
def factors(n):
    ps=set()
    while n%2==0:n//=2
    i=3
    while i*i<=n:
        if n%i==0:
            ps.add(i)
            while n%i==0:n//=i
        i+=2
    if n>1:ps.add(n)
    return ps
def explore(bases, limit=70, start=1, collect=None):
    k=len(bases)
    count=0; best=0; longest=None
    word=[]
    def visit(t,e,marks):
        # marks[i]=(greatest used l-power, residue of the current centre)
        nonlocal count,best,longest
        count+=1
        dep=len(word)
        if best<dep:
            best=dep;longest=word[:]
        if dep>=limit:return collect is None
        times=set()
        last=t+bases[-1]
        for l,(v,x) in zip(bases,marks):
            if v==1:
                times.add(t+l-(t-1)%l)
                times.add(t+l-(t+1)%l)
            elif x%l in (1,l-1):
                u=t+l-(t-x)%l
                last=min(last,u)
                times.add(u)
        for u in times:
            if u>last:continue
            opts=[(1,[])]
            for l,(v,x) in zip(bases,marks):
                if (u-x)%l and v>1 or u%l not in (1,l-1):
                    for _,z in opts:z.append((v,x))
                else:
                    if u-t>l:
                        for _,z in opts:z.append((v,x))
                        continue
                    powers=[]
                    h=u-1 if u%l==1 else u+1
                    m=l
                    if v==1:powers.append((1,(v,x)))
                    while h%m==0 and (u-x)%min(m,v)==0:
                        powers.append((m,(m,u%m) if m>v else (v,x)))
                        m*=l
                    opts=[(d*m,z+[y]) for d,z in opts for m,y in powers]
            for d,z in opts:
                if d==1:continue
                if collect is not None:collect.add(e+d-1)
                word.append((u,d))
                if visit(u,e+d-1,[(v,(x-d+1)%v) for v,x in z]):return True
                word.pop()
        return False
    visit(start,0,[(1,0)]*k)
    return best,count,longest
def get_far(p,q):
    es=set()
    for t in (2,4):explore((p,q),7,t,es)
    return {r for e in es for j in (-1,1,3) for r in factors(abs(e-j)) if r>7*q+3}
def main():
    before=perf_counter()
    fail=[]
    total=nodes=extrap=0
    peak=(0,)
    for p,q,rs,e in pairs():
        if e:
            more=get_far(p,q)
            extrap+=len(more)
            rs+=sorted(more)
        for r in rs:
            b,c,w=explore((p,q,r),50)
            total+=1;nodes+=c
            if peak[0]<b:
                peak=b,(p,q,r),w
                print(total,'record',peak,c,flush=True)
            if b==50:
                fail.append((p,q,r))
            if total%5000==0:
                print(total,nodes,extrap,len(fail),peak[:2],perf_counter()-before,flush=True)
    print(total,nodes,extrap,len(fail),peak,perf_counter()-before)
    print(fail[:80])
if __name__=="__main__":main()
