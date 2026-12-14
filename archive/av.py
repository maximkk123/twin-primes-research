from collecttool import bj
from collections import Counter
import statistics
def daps(n):
    l=list(bj(n))
    if not l:return 0,0,0,0,0
    k,d,h,b,S=l[-1]
    return (S+d-1)/n,k/n, max(j[1] for j in l)/n, len(l), (S+d-1)/k
for N in [100,1000,10000,50000,200000,1000000]:
    z=[daps(n) for n in range(N,N+min(N,700 if N<100000 else 100))]
    print(N,[tuple(round(x,3) for x in (statistics.median(c),statistics.mean(c),max(c))) for c in zip(*z)],flush=True)
