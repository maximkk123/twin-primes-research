"""Checks for Parts M, N and O. Python 3.10+ with the standard library.
Includes exact comparisons of powers and rational coefficients.
Finite recurrence tests cannot prove infinitude.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd, lcm, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def factors(n):
    p = 2
    while p*p <= n:
        if n%p == 0:
            b = 1
            while n%p == 0:
                n //= p
                b *= p
            yield p,b
        p += 1
    if n > 1:
        yield n,n


def core(n):
    if n == 0:
        return 0
    d = -1 if n < 0 else 1
    for p,r in factors(abs(n)):
        while r%p == 0:
            r //= p
            d *= p
            if r%p == 0:
                r //= p
                d //= p
    return d


def tree():
    # M. Compare two counts for small Z. The first enumerates all small
    # initial states and the second enumerates all predecessors.
    Z = 20
    straight = {}
    back = {}
    extra = 0
    for w in range(1,Z):
        for y in range(1,2*Z**3+1):
            x = y
            for z in range(w+1,Z+1):
                if x < z*z-1 and x <= 2*Z:
                    straight[z,w,y] = x
                x -= gcd(x,z*z-1)
                if x == 0:
                    break
    for z in range(2,Z+1):
        for x in range(1,min(z*z-2,2*Z)+1):
            ratio = Q(x,z*z-1)
            h,b = ratio.numerator,ratio.denominator
            current = {x}
            for w in range(z-1,0,-1):
                previous = set()
                for y in current:
                    check((z,w,y) not in back,z,w,y)
                    back[z,w,y] = x
                    i = z-w
                    u = h*(i*i-2*i)+b*(y-x)
                    v = h*(i*i+2*i)+b*(y-x)
                    check(u*v != 0)
                    if w == 1:
                        continue
                    g = gcd(w*w-1,y)
                    # Include even subtractions here to check a wider
                    # class of states.
                    for f in range(1,g+1):
                        if g%f == 0 and gcd(w*w-1,y+f) == f:
                            check((u*v)%f == 0 and f <= Z*Z and y+f <= 2*Z**3)
                            previous.add(y+f)
                            extra += 1
                current = previous
    check(straight == back)
    print("M. Triples and transitions",len(straight),extra)


def cylinders():
    # N. Exact law in the finite model modulo 3^3 5^2 7 11.
    M = 27*25*7*11
    primes = tuple(factors(M))
    labels = [tuple() for _ in range(M)]
    sums = [0]*M
    periods = [1]*M
    count = 0
    for k in range(1,14):
        groups = defaultdict(list)
        for n,H in enumerate(labels):
            groups[H].append(n)
        for H,group in groups.items():
            n0 = group[0]
            prev = periods[n0]
            s = sums[n0]
            available = {p:{n%p for n in group} for p,_ in primes if prev%p}
            options = {}
            for p,A in available.items():
                options[p] = {r for r in A if ((r+k)**2-1)%p == (r*r-k-s)%p == 0}
            observed = Counter()
            for n in group:
                check(periods[n] == prev and sums[n] == s)
                d = gcd((n+k)**2-1,n*n-k-s,M)
                actual = tuple(p for p in available if d%p == 0)
                observed[actual] += 1
                labels[n] += (d,)
                sums[n] += d-1
                periods[n] = lcm(prev,d)
            mass = 0
            for hit,frequency in observed.items():
                prediction = Q(1)
                for p,A in available.items():
                    a = Q(len(options[p]),len(A))
                    check(a >= Q(len(options[p]),p))
                    prediction *= a if p in hit else 1-a
                check(prediction == Q(frequency,len(group)),k,hit,prediction)
                mass += prediction
                count += 1
            check(mass == 1)
    print("N. Conditional probabilities",count,"finite histories",len(set(labels)))


def discriminants():
    checked = 0
    for m in range(2,35):
        for h in range(1,m):
            if gcd(m,h)>1:
                continue
            for k in range(1,21):
                for s in range(0,21,2):
                    a = [m*m-4*h*((m-h)*i-h*s-m*sigma)
                         for i in [k,k+1] for sigma in [1,-1]]
                    check(len(set(a))==4)
                    for d,j in Counter(map(core,a)).items():
                        if j>=3:
                            check(abs(d) in [1,2],m,h,k,s,a)
                    checked += 1
    print("N. Discriminant quadruples",checked)


def weights():
    gamma,c = Q(77,100),Q(7,200)
    lower=Q(9876,10000)
    check(2**100*Q(2,5)**77 > lower**100)
    v0=lower*(1+9*c/25)
    v2=lower*(gamma*(gamma+1)/50+
              c/25*(1+6*(gamma+2)/5+9*(gamma+2)*(gamma+3)/50))
    check(v0>1 and v2>c and 4*c<gamma)
    print("O. Strict lower bounds",v0,v2)
    Q0 = 240
    goals={(u,v) for u in range(1,Q0+1) for v in range(1,Q0+1) if gcd(u,v)==1}
    stack=[((1,0),(0,1))]
    seen=set()
    while stack:
        (a,b),(c,d)=stack.pop()
        check(a*d-b*c==1)
        p,q=a+c,b+d
        if p+q>2*Q0:
            continue
        check((p,q) not in seen)
        seen.add((p,q))
        stack.extend([((a,b),(p,q)),((p,q),(c,d))])
    check(goals<=seen and len(goals)*4>=Q0*Q0)
    print("O. Coprime pairs covered",len(goals),"in a square of side",Q0)


def windows():
    # O. Identity including every intervening subtraction, even those of size 1.
    checked = matched = mixed = 0
    for n in range(2,501):
        a = n*n-1
        data = []
        for t in range(n+1,4*n+1):
            if a==0:
                break
            d = gcd(a,t*t-1)
            sides = [gcd(d,t-1),gcd(d,t+1)]
            b,u = min(sides),max(sides)
            sign = 1 if sides[1]==u else -1
            q = (t+sign)//u
            check(b*(t+sign)==q*d)
            mixed += int(b>1)
            for v,eps,p,y,e in data[-7:]:
                g=t-v+sign-eps
                total=y-e-a
                # Check the identity after multiplying by both denominators.
                check((y-e)*(t+sign)-a*(v+eps)==g*(y-e)+total*(v+eps))
                check((p*(y-e))%(v+eps)==0 and (q*a)%(t+sign)==0)
                if g==0:
                    check(gcd(e,d)<=3 and (v+1)//lcm(p,q)<=3)
                    matched += 1
                else:
                    check(g%gcd(p,q)==0 and lcm(p,q)*abs(g)>=p*q)
                checked += 1
            data.append((t,sign,q,a,d))
            a -= d
    print("O. Pairs, matching linear factors, mixed GCDs",checked,matched,mixed)


if __name__=="__main__":
    tree()
    cylinders()
    discriminants()
    weights()
    windows()
