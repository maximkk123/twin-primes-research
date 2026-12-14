"""Finite part of the bound on the number of events with three primes.
Python 3.9+. Integer arithmetic only, no external libraries.
Run python check_powers.py
See Part X. The starting clock in the tree reads start+1. The value start
is the instant before the first check. If visit reaches the limit and
returns True with collect=None, the desired length bound is UNVERIFIED.
With collect set, the search visits all branches through the limit.
"""
from math import isqrt
def ps(n):
    v=[True]*(n+1)
    for i in range(2,isqrt(n)+1):
        if v[i]:v[i*i::i]=[False]*((n-i*i)//i+1)
    return [i for i in range(3,n+1,2) if v[i]]
def bound(p):
    # Nine intervals of at most p+6 residues each.
    U=1
    while U*p<=9*(p+6):U*=p
    return max(2*p+24,2*(U+1))
def pairs():
    sl=ps(5000)
    for p in sl:
        if p>330:break
        for q in sl:
            if q>bound(p):break
            if q>p:
                extras= not (p>=11 and p*p>7*q+5)
                rs=[r for r in sl if q<r<=7*q+3 and p*p<=22*r+3]
                if rs or extras:
                    yield p,q,rs,extras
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
def explore(bases, limit=13, start=1, collect=None):
    k=len(bases)
    count=0; best=0; longest=None
    word=[]
    def visit(t,e,marks):
        # Store the highest power used and the center residue for each base.
        nonlocal count,best,longest
        count+=1
        dep=len(word)
        if best<dep:
            best=dep;longest=word[:]
        if dep>=limit:return collect is None
        # First representative of each possible sign after t.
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
            # Enumerate possible divisors. These conditions are necessary only.
            opts=[(1,[])]
            for l,(v,x) in zip(bases,marks):
                if ((u-x)%l and v>1) or u%l not in (1,l-1):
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
    total=nodes=extra_pairs=0
    extras=[]
    peak=(0,)
    for p,q,rs,e in pairs():
        if e:
            extra_pairs+=1
            for r in sorted(get_far(p,q)):
                extras.append((p,q,r))
                rs.append(r)
        for r in rs:
            b,c,w=explore((p,q,r))
            if b>=13:
                raise ArithmeticError((p,q,r,w))
            total+=1
            nodes+=c
            if peak[0]<b:peak=b,(p,q,r),w
    print("Main triples",total-len(extras))
    print("Additional pairs and triples",extra_pairs,extras)
    print("Total triples and nodes",total,nodes)
    print("Maximum length and an example in the relaxed tree",peak)
    if (total,extra_pairs,nodes,extras,peak[0])!=(108128,182,9104107,[(3,7,61)],12):
        raise ArithmeticError("Verification totals disagree.")
if __name__=="__main__":main()
