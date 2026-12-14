from schedule import *
from itertools import accumulate
from math import log10
def pre(U,word,c,full=True):
 H=list(accumulate([p-1 for k,p in word],initial=0))
 assert H[-1]==c*(c-1)
 pres={q:((1-k)*pow(c,-1,q)+1)%q for k,q in word}
 assert len(pres)==len(word) and all(pres.values()),pres
 ps=prime_list(U)
 bad={}
 for p in ps:
  if p in pres:continue
  bad[p]={0}
  D={v%p for s in H for v in (s-1,s+1)}
  if full:
   bad[p].update(w for w in range(1,p) if c*(w-1)*(c*(w-1)+1)%p in D)
  else:
   for w in range(1,p):
    x=c*(w-1)
    if x*(x+1)%p not in D:continue
    for s,k,v in zip(H,[0]+[k for k,q in word],[k for k,q in word]+[None]):
     if (x*(x+1)-s)%p in [1,p-1]:
      if v is None or k+1+(-x-k-1+x*(x+1)-s)%p<=v:
       bad[p].add(w)
       break
 assert all(len(s)<p for p,s in bad.items())
 return pres,bad
def wheel(pres,bad,X,extra=0):
 T=pres.copy()
 for p in bad:
  if p<=X:
   T[p]=next(i for i in range(1,p) if i not in bad[p])
 for p in bad:
  if p>X and len(bad[p])>extra>0 and 1 not in bad[p]:T[p]=1
 n,M=0,1
 for p,r in T.items():
  n+=M*((r-n)*pow(M,-1,p)%p)
  M*=p
 mf={p:1 for p in T if T[p]==1}
 F=prod(mf)
 while F*F<=M*10**13:
  assert T[2]==1
  if (n-1)%(2**(mf[2]+1)):n+=M
  M*=2
  mf[2]+=1
  F*=2
 return n,M,mf
if __name__=='__main__':
 U,word,c=json.loads((ROOT/'s1350.json').read_text())
 for full in [True,False]:
  pres,bad=pre(U,word,c,full)
  for X in (50,100,150,200,250,300,350,400,450,500,550,600,700,800,900,1000,1300):
   n,M,mf=wheel(pres,bad,X)
   den=prod(1-len(s)/p for p,s in bad.items() if p>X)
   print(full,X,round(log10(M)),round(log10(prod(mf))),den,round((log(M)+20)**3*4/(1.78*log(U))**3/den))
