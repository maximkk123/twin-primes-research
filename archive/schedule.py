"""Build a prescribed word of 24 jumps at clocks congruent to +1."""
from math import gcd,isqrt,prod,log,exp
from random import Random
import json
from pathlib import Path
import sys
ROOT=Path(__file__).parent
def prime_list(X):
 s=bytearray(b'\1')*(X+1)
 for p in range(2,isqrt(X)+1):
  if s[p]:
   s[p*p::p]=b'\0'*((X-p*p)//p+1)
 return [p for p in range(2,X+1) if s[p]]
def gen(U=1150,m=24,seed=13,cut=19,trials=2000):
 rng=Random(seed)
 ps=prime_list(U)
 small=[p for p in ps if p<=cut and p>2]
 Q=[p for p in ps if p>U//2 and p%3==1]
 roots={p:{} for p in Q}
 for p in Q:
  for a in range(p):
   roots[p].setdefault((a*(a+1)-1)%p,[]).append(a)
 def ok(x,p):return x%p not in {0,2,p-2}
 best=0
 for a in range(trials):
  H=[0]
  word=[]
  k=0
  for i in range(m):
   pts=[]
   for p in Q:
    s=H[-1]+p-1
    if i+1==m:
     r=isqrt(s)
     if r*(r+1)!=s:continue
    if any((s+1)%l<1 or (s-1)%l<1 for l in small):continue
    av=roots[p].get(H[-1]%p,[])
    if len(av)!=2:continue
    if any(not ok(s-h,q) or q==p for h,(t,q) in zip(H,word)):continue
    if any(not ok(H[-1]-h,p) for h in H[:-1]):continue
    cand=[]
    for n in av:
     g=(-n-k)%p+1
     if g>=max((p+2)//3 if not i else 0,25):cand.append(g)
    if not cand:continue
    g=min(cand)
    pts.append((g*rng.uniform(.25,1.3),p,g))
   if not pts:break
   pts.sort()
   _,p,g=pts[rng.randrange(min(6,len(pts)))]
   H.append(H[-1]+p-1)
   k+=g
   word.append((k,p))
  best=max(best,len(word))
  if len(word)==m:
   c=isqrt(H[-1])+1
   if any(any((h+1)%p==0 or (h-1)%p==0 for h in H) for p in ps if c%p==0):continue
   def valid(p):
    bad={v%p for s in H for v in (s+1,s-1)}
    return any(c*(w-1)*(c*(w-1)+1)%p not in bad for w in range(1,p))
   if any(not valid(p) for p in ps if p<4*len(H)+2):continue
   return a,word,c
 return best,None,None

if __name__=='__main__':
 for U in (1000,1110,1170,1200,1350,1400,1500,1700,1800):
  a,word,c=gen(U,cut=11,trials=500)
  print(U,a,word,c,flush=True)
  if word: (ROOT/('s'+str(U)+'.json')).write_text(json.dumps((U,word,c)))
