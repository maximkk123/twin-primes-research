"""Identities from Section 12. Keep check_twin.py in the same directory.

The first test uses canonical paths. To test individual congruences when
genuine coincidences are scarce, the second checks all solutions of
a_k = n^2 - k - s for small even s, including unreachable states.
The third test enumerates square roots modulo composite numbers.
Run with Python 3.10 or later
    python check_lattice.py
"""
from collections import Counter, defaultdict
from math import gcd, isqrt

from check_twin import chain, prime, require


def identities(n, t, d, h, b, s):
    require(n*n-(t-n)-s == d*h and t*t-1 == b*d and gcd(h,b) == 1, n,t,d)
    require((t-1)*(t+1) % b == 0 and b>h>=1, n,t,b,h)
    a = b*b + 4*h*h - h*b*(4*s+1)
    require(a and (2*h*t+b)**2-h*b*(2*n+1)**2 == a, n,t,h,b,s)
    if d & 1:
        dm, dp = gcd(t-1,d), gcd(t+1,d)
        u,v = (t-1)//dm, (t+1)//dp
        require(dm*dp==d and u*v==b and gcd(u,v)<=2, t,d,h,b)
        if d>t+1:
            require(dm>1 and dp>1, d, t)
    return (t//b,n)


def canonical(count):
    for n in range(65,2049):
        events,*_ = chain(n)
        N = 1 << ((n-1).bit_length()-1)
        for k,d,s,h,b in events:
            if s>N or d<N or prime(d):
                continue
            t = n+k
            identities(n,t,d,h,b,s)
            B = 1 << ((n*n//d).bit_length()-1)
            require(B*d<=n*n<2*B*d and B<=4*N, n,d)
            require((b-h)*d==2*n*k+k*k+k+s-1, n,k,s)
            count["canonical"]+=1


def directions(points,h,b,count):
    if isqrt(h*b)**2 == h*b:
        count["square_groups"]+=1
        return
    if len(points)<2:
        return
    j,ell,m0 = 0,0,0
    q0,n0 = points[0]
    q1,n1 = points[-1]
    require(q1>q0 and n1>n0, h,b,points)
    j = gcd(q1-q0,n1-n0)
    ell,m0 = (q1-q0)//j,(n1-n0)//j
    if any((n-n0)*ell != (q-q0)*m0 for q,n in points):
        count["noncollinear"]+=1
        return
    count["linear"]+=1
    count["span_larger_than_one"] += j>1
    require(len(points)<=j+1 and gcd(m0,ell)==1, h,b,points)
    z = m0*m0-h*b*ell*ell
    c = (b+h)*ell-2*m0
    w = b-h
    require(z and gcd(z,ell)==1 and c>=0 and gcd(ell,c)<=2, h,b,j,ell,m0)
    require(4*z == c*c-2*(b+h)*ell*c+ell*ell*w*w, h,b,j,c)
    require((4*z-c*c)%ell == 0, h,b,ell)
    if c:
        require(((ell*w)**2-4*z)%c == 0, c,ell,w,z)
        require((c*c+ell*ell*w*w-4*z)//(2*ell*c)==b+h, b,h,ell,c)
        count["positive_c"]+=1
    else:
        require(ell<=2 and 4*z==ell**2*w**2, c,ell,w,z)
        count["zero_c"]+=1


def enlarged(count):
    for N in (256,1024,4096,16384):
        for b in range(2,97):
            for h in range(max(1,b-2*isqrt(b)),b):
                if gcd(b,h)!=1:
                    continue
                groups = defaultdict(list)
                for r in range(b):
                    if (r*r-1)%b:
                        continue
                    for t in range(N+1+(r-N-1)%b,4*N+1,b):
                        d = (t*t-1)//b
                        c = h*d+t
                        n = (isqrt(4*c+1)-1)//2
                        if n*(n+1)<c:
                            n+=1
                        s = n*(n+1)-c
                        if not (N<n<=2*N and t>n and not s%2 and s<=N//5):
                            continue
                        qn = identities(n,t,d,h,b,s)
                        groups[r].append(qn)
                        count["enlarged_points"]+=1
                for points in groups.values():
                    directions(points,h,b,count)


def roots(count):
    for c in range(1,1801):
        sq = max(d for d in range(1,isqrt(c)+1) if c%(d*d)==0)
        tau = sum(c%d==0 for d in range(1,c+1))
        roots = Counter((x*x)%c for x in range(c))
        require(max(roots.values())<=4*tau*sq,c)
        count["root_classes"]+=c


if __name__=="__main__":
    counts = Counter()
    canonical(counts)
    enlarged(counts)
    roots(counts)
    for k in ("canonical","linear","positive_c","span_larger_than_one"):
        require(counts[k]>0,k)
    print("OK",dict(counts))
