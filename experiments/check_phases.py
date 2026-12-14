"""Local probability and finite phase sum checks.

Use Python 3.10+ and the standard library. The --limit option bounds
total loss and --primes sets the cutoff for the Euler product.
This tests a lower bound for a truncated set of constants. It gives
no bound for the number of prime pairs at a particular N.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt

def require(test, *args):
    if not test:
        raise AssertionError(args)

def primes_to(z):
    sieve = bytearray(b'\1')*(z+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(z)+1):
        if sieve[p]:
            sieve[p*p::p] = b'\0'*((z-p*p)//p+1)
    return [p for p in range(3,z+1,2) if sieve[p]]

def legendre(a,p):
    x = pow(a,(p-1)//2,p)
    return -1 if x==p-1 else x

@lru_cache(None)
def rho(s,p):
    return 2+legendre(4*s+5,p)+legendre(4*s-3,p)

def active(s,p,r):
    return ((r*r+r-s)**2-1)%p==0

@lru_cache(None)
def factor(v):
    require(v>0 and v%2==1,v)
    p = 3
    a = []
    while p*p<=v:
        if v%p==0:
            power = 1
            while v%p==0:
                v //= p
                power *= p
            a.append((p,power))
        p += 2
    if v!=1:
        a.append((v,v))
    return tuple(a)

@lru_cache(None)
def tests(k,s):
    # For each sign and prime we know the highest modulus q to test
    # and the unique class r giving divisibility by q.
    info = {}
    for eps in (1,-1):
        r = eps-k
        val = abs(r*r-k-s)
        for p,q in factor(val):
            info.setdefault(p,[]).append((q,r))
    return tuple((p,tuple(info[p])) for p in sorted(info))

START = (1,0,frozenset())

@lru_cache(100000)
def transitions(p,crt,tt):
    # The state specifies n = r + m*j, with j mod p outside bad.
    m,r,bad = crt
    options = []
    if m==1:
        ex = bad.union(u%p for q,u in tt)
        if len(ex)<p:
            options.append((1,(1,0,ex)))
    else:
        # Find the highest common power up to m.
        low = 1
        for q,u in tt:
            power = p
            while power<=min(m,q) and (u-r)%power==0:
                low = power
                power *= p
        if low<m:
            return ((low,crt),)
        ex = bad.union(((u-r)//m)%p for q,u in tt if q>m and (u-r)%m==0)
        if len(ex)<p:
            options.append((m,(m,r,ex)))
    for q,u in tt:
        if q<=m or (u-r)%m or ((u-r)//m)%p in bad:
            continue
        power = m*p
        while power<=q:
            ex = frozenset([u//power%p]) if power<q else frozenset()
            options.append((power,(power,u%power,ex)))
            power *= p
    return tuple(options)

EMPTY=(START,)

@lru_cache(120000)
def grouped(p,states,tt):
    # A first common divisor can occur with either sign.
    # Combine the corresponding disjoint local classes.
    merges = {}
    for crt in states:
        for power,new in transitions(p,crt,tt):
            merges.setdefault(power,[]).append(new)
    return tuple((d,tuple(rows)) for d,rows in merges.items())

def choices(k,s,classes,maxd):
    tt = tests(k,s)
    def visit(i,d):
        if i==len(tt):
            yield d
            return
        p,t = tt[i]
        old = classes.get(p,EMPTY)
        for ca,state in grouped(p,old,t):
            if ca*d<=maxd:
                classes[p] = state
                yield from visit(i+1,ca*d)
        if old is EMPTY:
            classes.pop(p,None)
        else:
            classes[p] = old
    yield from visit(0,1)

@lru_cache(180000)
def weight(s,p,crt):
    m,r,bad = crt
    h = p-rho(s,p)
    if h==0:
        return (0,1)
    if m==1:
        return (h-sum(not active(s,p,b) for b in bad),h)
    if active(s,p,r):
        return (0,1)
    return (p-len(bad),m*h)

@lru_cache(350000)
def class_mass(s,p,states):
    values=[weight(s,p,crt) for crt in states]
    den=max(v[1] for v in values)
    require(all(v[1] in (1,den) for v in values))
    return sum(v[0] for v in values),den,sum(v[0]>0 for v in values)

def enumerate_histories(limit,details=False):
    reached = Counter()
    count = Counter()
    nonzero = Counter()
    classes = {}
    split,good_split=Counter(),Counter()
    def mark(i,s):
        count[i,s] += 1
        if details:
            k=1
            for states in classes.values(): k*=len(states)
            split[i,s]+=k
        if rho(s,3)==3:
            return
        a,b,part = 1,1,1
        for p,states in classes.items():
            va,vb,num = class_mass(s,p,states)
            part *= num
            if va==0:
                return
            a *= va
            b *= vb
        reached[i,s] += F(a,b)
        nonzero[i,s] += 1
        if details: good_split[i,s]+=part
    def visit(k,s,i,last):
        if s+2>limit or k>last+limit-s+1 or k>3*limit//2:
            return
        for d in choices(k,s,classes,limit-s+1):
            if d==1:
                visit(k+1,s,i,last)
            else:
                require(k-last<=d,k,last,d)
                mark(i+1,s+d-1)
                visit(k+1,s+d-1,i+1,k)
    mark(1,0)
    visit(1,0,1,0)
    by_s = Counter()
    for (i,s),v in reached.items():
        by_s[s]+=v
    require(all(v<=1 for v in by_s.values()))
    if details:
        return reached,count,nonzero,split,good_split
    return reached,count,nonzero


def jacobi(a,n):
    require(n>0 and n%2==1)
    ret = 1
    a %= n
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):
                ret = -ret
        if n%4==3 and a%4==3:
            ret = -ret
        a,n = n%a,a
    return ret if n==1 else 0


def l_interval(d,blocks=1024):
    # Whole periods modulo |d|, then two terms of a geometric series
    # with a remainder bound. Scaling applies only to sums of fractions.
    mod = abs(d)
    row = [(i,jacobi(i,mod)) for i in range(1,mod+1)]
    require(sum(s for i,s in row)==0,d)
    require(jacobi(2,mod)==-1,d)
    scale = 10**23
    total = sum((scale*s)//(k*mod+i)
                for k in range(blocks) for i,s in row)
    lo = F(total,scale)
    hi = F(total+blocks*mod,scale)
    for j in (1,2):
        c = F(sum((-i)**j*s for i,s in row),mod**(j+1))
        a = c*F(1,j*blocks**j)
        b = a+c*F(1,blocks**(j+1))
        lo += min(a,b)
        hi += max(a,b)
    # The error over periods k >= blocks is at most the sum of k^(-4).
    err = F(1,3*blocks**3)+F(1,blocks**4)
    require(lo>err,d)
    return lo-err,hi+err

def k_factor(s,primes):
    # Return an interval with a factor common to all s.
    # Apply the correction for p>primes[-1] after division.
    unit = 10**28
    lo = hi = unit
    for p in primes:
        a,b = legendre(4*s+5,p),legendre(4*s-3,p)
        num = (p-2-a-b)*p**3
        den = (p-1)**2*(p-a)*(p-b)
        if num==0:
            return F(0),F(0)
        lo = lo*num//den
        hi = (hi*num+den-1)//den
    lo,hi = F(lo,unit),F(hi,unit)
    for d in (4*s+5,4*s-3):
        a,b = l_interval(d)
        lo /= b
        hi /= a
    return lo,hi

def factors(shifts,z):
    primes = primes_to(z)
    last = primes[-1]
    require(last>=1000)
    ratio = {0:(F(1),F(1))}
    l0,h0 = k_factor(0,primes)
    err = F(22,last)
    for s in sorted(shifts):
        if not s:
            continue
        a,b = k_factor(s,primes)
        ratio[s]=a/h0*(1-err), b/l0/(1-err)
    return ratio

def interval(a,b,digits=6):
    scale=10**digits
    floor=(a*scale)//1
    ceil=-((-b*scale)//1)
    def as_decimal(t):
        return '%d.%0*d'%(t//scale,digits,t%scale)
    return '['+as_decimal(floor)+', '+as_decimal(ceil)+']'

def show(reached,ratio,limit):
    for cap in sorted({s for s in [0,2,6,8,10,20,40,60,80,100,limit] if s<=limit}):
        section = [(i,s,h) for (i,s),h in reached.items() if s<=cap]
        totals = [sum((h*ratio[s][j] for i,s,h in section),F(0)) for j in range(2)]
        print('s<=%d, i<=%d, sum/K0'%(cap,max(i for i,s,h in section)),interval(*totals))
    for ix in [2,3,4,5,6,7,8,9,10]:
        section=[(s,h) for (i,s),h in reached.items() if i==ix]
        if section:
            vals=[sum((h*ratio[s][j] for s,h in section),F(0)) for j in range(2)]
            print('i=%d, s<=%d, sum/K0'%(ix,limit),interval(*vals))


def independent(limit=14):
    """Alternative enumeration. Generate all g<=d, then verify the local
    GCDs directly by testing residue classes one prime power at a time."""
    total,positive,weighted=Counter(),Counter(),Counter()
    def check(word,i,s):
        powers={}
        step=[]
        sh=0
        for k,d in enumerate(word,1):
            step.append((k,d,sh))
            for val in (k*k-3*k+1-sh,k*k+k+1-sh):
                for p,q in factor(abs(val)):
                    powers[p]=max(q,powers.get(p,1))
            sh+=d-1
        require(sh==s)
        w=F(1)
        if all(active(s,3,r) for r in range(3)):
            w=F(0)
        for p,q in sorted(powers.items()):
            denom=hits=ok=0
            for n in range(q):
                allow=not active(s,p,n)
                denom+=allow
                for k,d,s0 in step:
                    a=n*n-k-s0
                    b=(n+k)**2-1
                    if gcd(gcd(a,b),q)!=gcd(d,q):
                        break
                else:
                    ok+=1
                    hits+=allow
            if not ok:
                return False
            if denom:
                w *= F(hits,denom)
            else:
                w=F(0)
        total[i,s]+=1
        if w:
            positive[i,s]+=1
            weighted[i,s]+=w
        return True
    def visit(word,i,s):
        if not check(word,i,s):
            return
        for d in range(3,limit-s+2,2):
            for g in range(1,d+1):
                k=len(word)+g
                # Test feasibility for each prime divisor with its exponent
                # before enumerating unrestricted lifts.
                possible=True
                for p,q in factor(d):
                    if all((r*r-k-s)%q for r in (1-k,-1-k)):
                        possible=False
                if possible:
                    visit(word+[1]*(g-1)+[d],i+1,s+d-1)
    visit([],1,0)
    require((weighted,total,positive)==enumerate_histories(limit))
    return sum(total.values()),sum(positive.values())

def self_test():
    small=independent()
    checks=0
    for s in range(0,120,2):
        for p in primes_to(97):
            require(rho(s,p)==sum(active(s,p,n) for n in range(p)),s,p)
            for d in (4*s+5,4*s-3):
                require(legendre(d,p)==jacobi(p,abs(d)),s,p,d)
            checks+=1
    print('independent, local tests',small,checks)

def main():
    parser=ArgumentParser()
    parser.add_argument('--limit',type=int,default=80)
    parser.add_argument('--primes',type=int,default=50000)
    args=parser.parse_args()
    require(0<=args.limit<=160 and args.primes>=1010)
    self_test()
    r,c,z,split,good=enumerate_histories(args.limit,True)
    print('parts, positive parts',sum(split.values()),sum(good.values()))
    print('histories, positive, nonempty pairs',sum(c.values()),sum(z.values()),len(r))
    print('max i all, positive',max(i for i,s in c),max(i for i,s in r))
    shifts={s for i,s in r}
    rat=factors(shifts,args.primes)
    show(r,rat,args.limit)
    if args.limit>=80:
        require(sum(j for (i,s),j in c.items() if s<=80)==414789)
        require(sum(j for (i,s),j in z.items() if s<=80)==125611)
        require(sum(j for (i,s),j in split.items() if s<=80)==471113)
        require(sum(j for (i,s),j in good.items() if s<=80)==139550)
        if args.primes>=50000:
            require(sum(r[i,s]*rat[s][0] for i,s in r if s<=80)>F(4488,1000))
    if args.limit>=108:
        require(sum(j for (i,s),j in c.items() if s<=108)==7089226)
        require(sum(j for (i,s),j in z.items() if s<=108)==1632916)
        require(sum(j for (i,s),j in split.items() if s<=108)==8108219)
        require(sum(j for (i,s),j in good.items() if s<=108)==1823950)
        require(max(i for i,s in r if s<=108)==23)
        if args.primes>=50000:
            require(sum(r[i,s]*rat[s][0] for i,s in r if s<=108)>F(5082,1000))
            require(sum(r[i,s]*rat[s][0] for i,s in r if i==2 and s<=108)>F(1073,1000))
    print('OK')
if __name__=='__main__':
    main()
