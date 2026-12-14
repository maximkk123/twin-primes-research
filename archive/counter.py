from math import gcd
def bad(M):
 for a in range(1,M+1):
    r=a;t=1
    while r>0:
        r-=gcd(M,r,t*t-1)
        t+=1
    if gcd(t*t-1,M)!=1:
        yield (M,a,t,gcd(a,M))
for M in [3,5,7,9,15,21,35,45,105,165,255,495,1155,15015]:
 c=list(bad(M)) if M<=3000 else list(b for a in [0] for _,b in zip(range(15),bad(M)))
 print(M,len(c),c[:20])
