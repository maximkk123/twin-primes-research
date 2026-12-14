from math import gcd,lcm,isqrt
from collections import Counter
import sys,time

def divisors(z):
 while z%2==0:z//=2
 return sorted([d for d in range(1,isqrt(z)+1) if z%d==0]+[z//d for d in range(1,isqrt(z)+1) if z%d==0 and z//d!=d])

def run(D=8,T=500,maxvisits=5000000,verbose=True):
 tests=Counter(); hists=Counter()
 div=[[],[]]+[divisors(t*t-1) for t in range(2,T+1)]
 jumps=[0,0]; ws=[0,0,0]
 start=time.perf_counter();surv=[]
 def extend(t,r,m,w,sl):
  if t>T:
   surv.append((jumps[:],sl))
   return
  assert w==ws[t]
  base=gcd(t*t-1,r-w,m)
  for e in div[t]:
   if e%base:continue
   v=gcd(e,m)
   if (r-w)%v:continue
   mm=m*(e//v)
   rr=r
   if mm>m:
    rr+=m*((w-r)//v*pow(m//v,-1,e//v)%(e//v))
    if any(gcd(i*i-1,rr-ws[i],mm)!=jumps[i] for i in range(2,t)):continue
   hists[t]+=1
   ww=w+e
   if t<=D: possible=None
   elif t==D+1:
    hz=Counter()
    for j in range(3,t+2):
     end=ww if j==t+1 else ws[j]
     a=set()
     for u in range(2,j):
      q=end-ws[u];v=j-u
      if q<2*v:continue
      z=gcd(q,v)
      a.add((q//z,v//z))
     hz.update(a)
    possible=[(x,y,t-c) for (x,y),c in hz.items() if t-c<=D]
   else:
    possible=[]
    for x,y,z in sl:
     val=x*(t+1)-y*ww
     dup=any(x*u-y*ws[u]==val for u in range(t,1,-1))
     if z< D or dup:possible.append((x,y,z+1-int(dup)))
   if possible is not None and not possible:continue
   jumps.append(e);ws.append(ww)
   tests[t]+=1
   extend(t+1,rr,mm,ww,possible)
   ws.pop();jumps.pop()
   if len(surv)>0:return
 extend(2,0,1,0,None)
 print(D,T,'end',max(hists),'paths',sum(tests.values()),'hist',sum(hists.values()),'time',round(time.perf_counter()-start,3),'surv',len(surv),surv[:1],flush=True)
 if verbose:print(hists,tests,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),300,verbose=False)
