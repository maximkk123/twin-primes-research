"""Finite tests for Sections 32, 33 and 35. Python 3.10+ and standard library.
Run alongside check_twin.py
    python check_levels.py
Small parameters suffice for tests of the exact local equalities and algorithm.
This computation leaves the asymptotic estimates unchecked.
"""
from collections import Counter
from math import gcd, prod
from random import Random
from check_twin import require, prime

def base(F):
    pows = {}
    for p in range(3, F+1, 2):
        if prime(p):
            x = p
            while x*p <= F:
                x *= p
            pows[p] = x
    return pows

def level_test(t0,C0,b,c,Z,F,stats):
    """Fix the residue classes of the start index, keeping t0 and C0 constant."""
    pp = base(F)
    whole = prod(pp.values())
    d = len(Z)
    require(1 <= b <= d and c >= 0)
    assigned = {p for p in pp if p <= d}
    Q = b*prod(pp[p] for p in assigned)
    J = 0
    predictions = []
    for z0 in sorted(Z):
        z, i, steps = z0, 0, []
        while True:
            if z not in Z:
                status = 'outside'
                break
            j = J+i
            s, r = divmod(z+c*j,b)
            if r:
                status = 'noninteger'
                break
            residue = b*C0+c*t0-z
            additions = []
            size = 1
            for p, power in pp.items():
                if p in assigned:
                    continue
                q, sig = max((gcd(residue-(b+c)*sg,power),sg) for sg in (-1,1))
                if q>1:
                    size *= q
                    additions.append((p, power, sig))
                    if size>F:
                        break
            if size>F:
                require(size<=F*F)
            for p, power, sig in additions:
                target = sig-t0-i if size>F else 0
                J += Q*(((target-J)*pow(Q,-1,power))%power)
                Q *= power
                assigned.add(p)
                stats['assigned'] += 1
            if size>F:
                status = 'forced'
                stats['largest_forced'] = max(stats['largest_forced'],size)
                break
            # Recompute the index and loss after the new assignments.
            j = J+i
            s = (z+c*j)//b
            require(s*b == z+c*j)
            t = t0+j
            m = Q//b
            e = gcd(C0-s-t,t*t-1,m)
            require(e == gcd(C0-s-t,t*t-1,whole))
            if e>F:
                status = 'large'
                break
            # The level now involves only assigned primes.
            for p in pp:
                if p not in assigned:
                    require(all((residue-(b+c)*sg)%p for sg in (-1,1)))
            if c==0 and gcd((C0-s)**2-1,m)==1:
                require(e==1)
                status = 'fixed'
                break
            steps.append(e)
            z += b*(e-1)-c
            i += 1
            require(i < 100000,'unexpectedly long test case')
        predictions.append((z0,steps,status))
        stats[status] += 1
        stats['before'] += len(steps)
    require(0<=J<Q and Q%b==0 and whole%(Q//b)==0)
    # Substitute the final class, computing all primes up to F independently.
    for z0,steps,status in predictions:
        for mult in (0,1,7,259):
            start = J + Q*mult
            z = z0
            stats['replays'] += 1
            for i,expected in enumerate(steps):
                t = t0+start+i
                s,r = divmod(z+c*(start+i),b)
                require(not r and z in Z)
                e = gcd(C0-s-t,t*t-1,whole)
                require(e==expected and e<=F and (Q//b)%e==0)
                z += b*(e-1)-c
                stats['replayed_steps'] += 1
            j = start+len(steps)
            t = t0+j
            s,r = divmod(z+c*j,b)
            if status=='outside':
                require(z not in Z)
            elif status=='noninteger':
                require(r!=0)
            elif status in ('forced','large'):
                require(not r and gcd(C0-s-t,t*t-1,whole)>F)
            else:
                require(status=='fixed' and c==0 and not r)
                require(gcd((C0-s)**2-1,whole)==1)
    stats['instances'] += 1

def test_levels():
    stats = Counter()
    rng = Random(87456218)
    for F in (5,7,9,11,13,15,19,21,25):
        for i in range(1600):
            t0,C0 = rng.randrange(10001), rng.randrange(10001)
            d = rng.randrange(1,9)
            b = rng.randrange(1,d+1)
            c = 0 if i%4==0 else rng.randrange(1,5*b+1)
            g = gcd(b,c)
            b //= g
            c //= g
            Z = set(rng.sample(range(-24,25),d))
            if i%3==0:
                Z = set(range(d))
            level_test(t0,C0,b,c,Z,F,stats)
    require(stats['replayed_steps']==4*stats['before'])
    require(all(stats[q]>5 for q in ('outside','noninteger','forced','large','fixed')))
    print('level predictions',dict(sorted(stats.items())),flush=True)


def prefix(mod,n):
    """Finite model from the canonical class to the first repetition."""
    seen, word, k, s = {}, [], 1, 0
    while True:
        t, a = n+k, n*n-k-s
        state = (t%mod,a%mod)
        if state in seen:
            first = seen[state]
            l, w = len(word)-first, sum(e for _,_,e in word[first:])
            require(l%mod==0 and w%mod==0)
            require(sum(e for _,_,e in word)<=mod*(mod+1))
            return word,first,l,w
        seen[state] = len(word)
        e = gcd(a,t*t-1,mod)
        word.append((k,s,e))
        k, s = k+1,s+e-1

def direct_cube(m,p,n):
    """Events with unit steps skipped modulo the larger modulus."""
    M = m*p**3
    k, C = 1,n*(n+1)
    ps = [q for q in range(3,max(m,p)+1,2) if M%q==0 and prime(q)]
    seen = set()
    while (k%M,C%M) not in seen:
        seen.add((k%M,C%M))
        g = gcd(C*C-1,M)
        if g==1:
            return False
        k += min((C-n-k)%q for q in ps if g%q==0)
        e = gcd(C-n-k,(n+k)**2-1,M)
        require(e>1)
        if e%p**3==0:
            return True
        C -= e-1
        k += 1
    return False

def test_cubes():
    stats = Counter()
    for m in (1,3,5,7,9,15,21):
        for p in (3,5,7,11,13,17):
            if m%p==0:
                continue
            M, q = m*p*p, p**3
            for n in range(M):
                word,start,length,cost = prefix(M,n)
                C = (4*max(m,2)**2)**3
                require(len(word)<=C*p*p and sum(x[2] for x in word)<=C*p*p)
                marked = [(i,k,s) for i,(k,s,e) in enumerate(word) if e%(p*p)==0]
                require(len(marked)<=2*m*m)
                stats['states'] += len(word)
                stats['positions'] += len(marked)
                for z in range(p):
                    v = n+z*M
                    occurs = False
                    for i,k,s in marked:
                        for h in range(p if i>=start else 1):
                            t, a = v+k+h*length, v*v-k-s-h*cost
                            if a%q==0 and (t*t-1)%q==0:
                                occurs = True
                                if i>=start:
                                    sign = 1 if t%q==1 else -1
                                    b, c = length//(p*p), cost//(p*p)
                                    D = (c-b)*k-b*s-c*sign
                                    require((b*v*v+c*v+D)%q==0)
                                break
                    require(occurs==direct_cube(m,p,v),m,p,v)
                    stats['lifts'] += 1
                    stats['cubes'] += int(occurs)
    # Check both lifting branches separately for all coefficients.
    for p in (3,5,7,11,13,17,19):
        for b in range(1,p):
            for c in range(p):
                for v in range(p**3):
                    r = v%p
                    D = (-b*v*v-c*v)%(p**3)
                    if (2*b*r+c)%p==0:
                        require((b*r*r+c*r+D)%(p*p)==0)
                        u = (v-r)//p
                        require((b*u*u+((2*b*r+c)//p)*u+(b*r*r+c*r+D)//(p*p))%p==0)
                        stats['singular'] += 1
                    else:
                        v0 = v%(p*p)
                        digit = (-(b*v0*v0+c*v0+D)//(p*p)*pow(2*b*r+c,-1,p))%p
                        require(v==v0+digit*p*p)
                        stats['simple'] += 1
    print('cube checks',dict(sorted(stats.items())),flush=True)

def test_tuples():
    # Check the residue pair count with one forbidden center coordinate.
    nstart,steps,tests = 0,0,0
    for p in (3,5,7,11):
        for t0 in range(p):
            for C0 in range(p):
                j,s = 1,0
                nstart += 1
                while j<=4*p:
                    t = t0+j
                    e = gcd(C0-s-t,t*t-1,p)
                    pairs = {((sig-j)%p,(sig+s)%p) for sig in (-1,1)}
                    require(len(pairs)==2 and ((t0,C0) in pairs)==(e==p))
                    require(len({v for _,v in pairs})==2)
                    s += e-1
                    j += 1
                    steps += 1
        for b in range(1,p):
            for c in range(p):
                if (b+c)%p==0:
                    continue
                for Q in range(p):
                    for sig in (-1,1):
                        on_line = {(u,v) for u in range(p) for v in range(p)
                                   if (b*v+c*u-Q-(b+c)*sig)%p==0}
                        via_clock = {((sig-j)%p, (sig+(Q+c*j)*pow(b,-1,p))%p) for j in range(p)}
                        require(len(on_line)==p and via_clock==on_line)
                        for omitted in range(p):
                            kept = sum(v!=omitted for _,v in via_clock)
                            require(kept==p-1 if c else kept in (0,p))
                            tests += 1
    print('tuples: starts, clocks, lines with omission',nstart,steps,tests)

if __name__=='__main__':
    test_levels()
    test_cubes()
    test_tuples()
    print('OK')
