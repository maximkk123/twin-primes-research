"""Enumerate rational ratios for Part I.

Use Python 3.10 or later without -O. The default runs the full computation.
H=K**2 already covers all a for arbitrary H because a<K.
Use --quick for a smaller range. No external modules are required.
"""
from argparse import ArgumentParser
from math import gcd, isqrt

def square_roots_one(c, spf):
    """All solutions of z^2=1 modulo c^2. spf stores the least prime divisor."""
    orig=c
    m=1
    roots=[0]
    count=1
    while c>1:
        p=spf[c]
        v=1
        while c%p==0:
            c//=p
            v*=p
        q=v*v
        local=[1,q-1]
        if p==2 and q>=8:
            local+=[q//2+1,q//2-1]
        inv=pow(m,-1,q)
        roots=[u+m*((w-u)*inv%q) for u in roots for w in local]
        m*=q
        count*=len(local)
    assert m==orig*orig and len(set(roots))==count
    assert all(0<=z<m and (z*z-1)%m==0 for z in roots)
    if orig<=80:
        assert sorted(roots)==[z for z in range(m) if (z*z-1)%m==0]
    return roots

def reverse_depth(z,x,limit):
    """All local predecessors at times -z-i with odd subtraction."""
    cur={x}
    peak=1
    states=0
    for i in range(1,limit+1):
        m=(z+i)**2-1
        nxt=set()
        states+=len(cur)
        for a in cur:
            g=gcd(m,a)
            for u in range(1,isqrt(g)+1):
                if g%u:
                    continue
                for d in (u,g//u):
                    if d%2 and gcd(a+d,m)==d:
                        nxt.add(a+d)
        if not nxt:
            return i,peak,states
        cur=nxt
        peak=max(peak,len(cur))
    raise RuntimeError(("Still nonempty after the cutoff",z,x,limit))

def pell_solutions(d,Z):
    """All solutions of z^2-d c^2=1 with 1<=z<=Z, c>0, using convergents."""
    root=isqrt(d)
    if root*root==d:
        return
    u,v,w=0,1,root
    p0,p1=0,1
    q0,q1=1,0
    while True:
        z=w*p1+p0
        c=w*q1+q0
        if z>Z:
            break
        if z*z-d*c*c==1:
            yield c,z
        p0,p1,q0,q1=p1,z,q1,c
        u=w*v-u
        assert (d-u*u)%v==0
        v=(d-u*u)//v
        assert v>0
        w=(root+u)//v

def pairs(K,top):
    """Enumerate by c up to top and then by d0. The ranges are disjoint."""
    Z=K*(K+1)
    spf=list(range(top+1))
    for i in range(2,isqrt(top)+1):
        if spf[i]==i:
            for j in range(i*i,top+1,i):
                if spf[j]==j:
                    spf[j]=i
    for c in range(2,top+1):
        if c%4==2:
            continue
        cc=c*c
        for b in square_roots_one(c,spf):
            low=c+1
            high=min(Z,K*c)
            for z in range(low+(b-low)%cc,high+1,cc):
                div=(z*z-1)//cc
                if div%2:
                    yield c,z,div
    for d in range(3,(Z*Z-1)//((top+1)**2)+1,2):
        for c,z in pell_solutions(d,Z):
            if c>top and z<=K*c:
                yield c,z,d

def candidates(K,H,top=None):
    a0=min(K-1,isqrt(H))
    if top is None:
        top=20*K
    for c,z,div in pairs(K,top):
        assert c*c*div==z*z-1 and div%2 and div>=3
        # z a^2 + c a - c^2 >= 0. Rounding down is safe.
        lo=max((c+K)//(K+1),(isqrt(c*c*(4*z+1))-c)//(2*z))
        hi=min(a0,c-1,K*c//z)
        for a in range(lo,hi+1):
            aa=a*a
            if not 2*c*(c-a)<=2*aa*z<=c*(c-a+K*a):
                continue
            if a*c%2 or gcd(a,c)>1:
                continue
            x=aa*div
            assert (z-x)%2==0 and 1<x
            yield a,c,z,x

def slow_check(K=18,H=25):
    """Independent check of the enumeration with crude bounds over a small range."""
    direct=set()
    for a in range(1,isqrt(H)+1):
        for c in range(a+1,(K+1)*a+1):
            if gcd(a,c)!=1:
                continue
            for z in range(2,K*(K+1)+1):
                if 2*c*(c-a)<=2*a*a*z<=c*(c-a+K*a):
                    div,r=divmod(z*z-1,c*c)
                    if r==0 and div%2 and (a*a*div-z)%2==0:
                        direct.add((a,c,z,a*a*div))
    for cut in (1,7,20*K):
        run=list(candidates(K,H,cut))
        assert set(run)==direct and len(run)==len(direct)
    for a,c,z,x in direct:
        q={x}
        i=0
        while q:
            i+=1
            q={v+d for v in q for d in range(1,v+1,2)
               if gcd(v+d,(z+i)**2-1)==d}
        assert i==reverse_depth(z,x,1000)[0]

def check(K,H,lim=10000):
    best=(0,)*6
    total=nstates=width=maxz=maxx=0
    for a,c,z,x in candidates(K,H):
        count,cm,states=reverse_depth(z,x,lim)
        best=max(best,(count,cm,a,c,z,x))
        nstates+=states
        total+=1
        width=max(width,cm)
        maxz=max(maxz,z)
        maxx=max(maxx,x)
    result=(total,nstates,width,maxz,maxx,best)
    print("K, H:",K,H)
    print("cases, states, max width, max z, max x, (depth, width, a, c, z, x):")
    print(result,flush=True)
    return result

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O.")
    parser=ArgumentParser()
    parser.add_argument("--quick",action="store_true")
    args=parser.parse_args()
    slow_check()
    if args.quick:
        assert check(1000,1000**2)==(9119,596126,291,978122,981552,
                                     (736,291,3,280,39201,176409))
    else:
        assert check(10000,10000**2)==(211534,36118048,737,99325601,99449757,
                                       (6216,609,5,1128,1064737,22274425))
    print("OK")
