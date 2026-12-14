"""Exhaustive check of the finite exceptions for three distinct odd primes."""
from math import gcd, prod
from itertools import combinations
def check(ok):
    if not ok:
        raise ArithmeticError('Verification failed')
def advance(m, primes, t):
    # Represent the fuel residue 0 by m.
    a = m
    t0 = t
    loss = jumps = 0
    while a:
        C = a+t
        w = gcd(m, C*C-1)
        if w == 1:
            return C % m, loss, jumps, 0
        # There are exactly a mod l unit steps before prime l first acts.
        gap = min(a % l for l in primes if w % l == 0)
        if gap >= a:
            return C % m, loss, jumps, 1
        a -= gap
        t += gap
        d = gcd(a,t*t-1,m)
        check(d > 1)
        jumps += 1
        loss += d - 1
        t += 1
        a -= d
        check(loss + t-t0 == m-a)
    return t % m, loss, jumps, int(gcd(m,t*t-1)>1)

def verify(primes):
    m = prod(primes)
    peak = peak_j = again= active= odd_case=0
    place = -1
    r0 = []
    for t0 in range(m):
        t1, loss, jumps, need = advance(m,primes,t0)
        if loss:
            active+=1
        check((t0-loss)%m==t1)
        exp = 3 in primes and t0%3==1 and (t0*t0-1)%m==0
        if need!=exp:
            odd_case+=1
        check(need==exp)
        if need:
            check(loss==m-1 and jumps==1)
            again+=1
            u, add, j, need = advance(m,primes,t1)
            if need:
                print('again2',primes,t0,t1,u,loss,add,flush=True)
                check(False)
            loss += add
            jumps += j
            check(loss==m+1 and jumps==2)
        r0.append(jumps)
        if loss>peak:
            place=t0
            peak=loss
        peak_j=max(peak_j,jumps)
        check(loss<=m+1)
    return (m,active,again,odd_case,peak,place,peak_j),r0

def possible(word,primes):
    """Necessary congruences for each pair of successive occurrences of a prime."""
    for l in primes:
        idx = [i for i,v in enumerate(word) if v%l==0]
        for u,v in zip(idx,idx[1:]):
            E=sum(x-1 for x in word[u+1:v])
            if E%l not in (l-1,1,3):
                return False
    return True

def all_pairs(primes, r0):
    """Count future events, continuing past the first zero."""
    m=prod(primes)
    B=[gcd(m,t*t-1) for t in range(m)]
    rows=[bytearray(r0)]
    best=(max(r0),0,r0.index(max(r0)))
    for a in range(1,m):
        sizes={b:gcd(a,b) for b in set(B)}
        vals=bytearray(m)
        for t,b in enumerate(B):
            g=sizes[b]
            vals[t]=int(g>1)+rows[a-g][(t+1)%m]
        r=max(vals)
        if r>best[0]:best=(r,a,vals.index(r))
        rows.append(vals)
    return best

def main():
    ps=[l for l in range(3,68,2) if all(l%i for i in range(3,l,2))]
    data=[]; tests=[]; extras=[]
    for p,q,r in combinations(ps,3):
        if p>19 or q>31:continue
        primes=(p,q,r)
        row,r0=verify(primes)
        data.append((p,q,r,*row))
        if p>=5:
            for gap in ((p,q),(q,p),(p,q,p)):
                if possible((r,p*q,r,*gap,r),primes):
                    extras.append((p,q,r,gap))
        if ((p==3 and ((q==5 and r<=21) or (7<=q<=13 and r<=3*q+2)))
            or primes==(5,7,11)):
            tests.append((all_pairs(primes,r0),primes))
    print('possible',extras)
    check(extras==[(5,7,11,(7,5))])
    print('all pairs',len(tests),sum(prod(pp)**2 for _,pp in tests),
          'peak',max(tests))
    check(max(tests)[0][0]<=29)
    print('triples',len(data),'sum M',sum(d[3] for d in data))
    print('active',sum(d[4] for d in data),'again',sum(d[5] for d in data))
    print('nonstandard',sum(d[6] for d in data),'max jumps',max(d[-1] for d in data))
    print(max(data,key=lambda d:d[-1]),max(data,key=lambda d:d[3]))
if __name__=="__main__":
    main()
