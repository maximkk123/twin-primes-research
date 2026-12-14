from math import gcd,lcm
def profile(M,ps,limit):
    table={}
    best=(0,0,0,0)
    top=(0,0,0)
    checksum=0;good=0;doubles=0
    for t0 in range(M):
        t=t0;c=t0
        jumps=0;total=0
        while True:
            m=gcd(c*c-1,M)
            if m==1:
                good+=jumps>0
                break
            a=(c-t)%M
            if a:
                if m not in table:table[m]=[p for p in ps if m%p==0]
                r=min(a%p for p in table[m])
                t+=r
                d=gcd(m,a-r)
            else:
                d=m
                if jumps:doubles+=1
            if d>limit:break
            t+=1;c-=d-1;jumps+=1;total+=d-1
            if jumps>1000:raise ValueError((M,t0))
        best=max(best,(total,t0,jumps,t-t0))
        top=max(top,(jumps,t0,total))
        checksum+=jumps
    print(M,limit,best,top,checksum,good,doubles,flush=True)
if __name__=='__main__':
    for w in [15,17,19]:
        M=lcm(*range(3,w+1,2))
        primes=[3,5,7,11,13,17,19]
        profile(M,primes,M)
        profile(M,primes,w)
