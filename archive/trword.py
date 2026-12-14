from triple import *

def valid(word,p,q,r):
    for l in p,q,r:
        prev=None
        sign=0
        for i,d in enumerate(word):
            if d%l:continue
            if prev is not None:
                E=sum(word[prev+1:i])-i+prev+1
                poss={-1:0,1:0}
                if sign==0:sign=3
                new=0
                for a in -1,1:
                    if not (sign & (1 if a==-1 else 2)):continue
                    for b in -1,1:
                        if (a+1-E-b)%l==0:new|=1 if b==-1 else 2
                if not new:return False
                sign=new
            prev=i
    return True
if __name__=="__main__":
    ps=[l for l in range(3,68,2) if all(l%i for i in range(3,l,2))]
    cand=[]
    for p,q,r in combinations(ps,3):
        if p>19 or q>31:continue
        if p>=5:
            A = p*q
            for u in [(p,q),(q,p),(p,q,p)]:
                if valid((r,A,r,*u,r),p,q,r):cand.append((p,q,r,u))
        else:
            if q==5 and r<=21 or 7<=q<=13 and r<=3*q+2:
                cand.append((p,q,r,None))
    print(cand,len(cand))
    print(sum((p*q*r)**2 for p,q,r,_ in cand))
