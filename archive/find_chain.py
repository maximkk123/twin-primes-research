"""Find an input realizing the 24 prescribed jumps and a final pair of primes."""
from chain_calc import *
from prime_fast import test
from time import perf_counter as clock
def sieve(w0,M,bad):
 params=[]
 for p,S in bad.items():
  if M%p==0:
   assert w0%p not in S
   continue
  inv=pow(M,-1,p)
  t=(1<<p)-1
  for a in S:
   t^=1<<((a-w0)*inv%p)
  x=(t*(((1<<(8*p))-1)//((1<<p)-1))).to_bytes(p,'little')
  params.append((p,x))
 return params

def jstream(w0,M,bad,t0=0,B=1<<22):
 from itertools import count
 masks=sieve(w0,M,bad)
 for i in count(t0,B):
  result=(1<<B)-1
  for p,y in masks:
   j=i//8%p
   z=(y[j:]+y[:j])*(1+B//(8*p))
   result&=int.from_bytes(z[:B//8],'little')
  s=result.to_bytes(B//8,'little')
  import re
  for m in re.finditer(rb'[^\0]',s):
   x=m[0][0]
   while x:
    v=x&-x
    yield i+8*m.start()+v.bit_length()-1
    x-=v

def validate(w,c,word,U,M):
 n=(w-1)*c
 C=n*(n+1)
 H=list(accumulate([p-1 for k,p in word],initial=0))
 ps=prime_list(U)
 seen={}
 for i,s in enumerate(H):
  for p in ps:
   for a in (-1,1):
    if (C-s+a)%p==0:
     if (C-s+a)%(p*p)==0:return 'p*p'
     assert i<len(word) and p==word[i][1] and a==-1 and p not in seen
     seen[p]=i
 assert len(seen)==24
 A=n*n-1
 E=[]
 for k in range(1,word[-1][0]+1):
  d=gcd(A,(n+k)**2-1)
  A-=d
  if d>1:
   if len(E)>=len(word) or [k,d]!=word[len(E)]:
    return ('early',k,d)
   E.append([k,d])
 assert E==word
 return True
if __name__=='__main__':
 U,word,c=json.loads((ROOT/'s1350.json').read_text())
 X=int(sys.argv[1]) if len(sys.argv)>1 else 410
 start=int(sys.argv[2]) if len(sys.argv)>2 else 0
 pres,bad=pre(U,word,c,True)
 w0,M,mf=wheel(pres,bad,X)
 assert prod(p**e for p,e in mf.items())**2>=M*10**13
 print('digits',len(str(w0)),len(str(M)),flush=True)
 small=prod(p for p in prime_list(5700) if p>U)
 nw=nt=n1=n2=ns=0
 t=clock()
 for j in jstream(w0,M,bad,start):
  w=w0+M*j
  nw+=1
  if nw%20000==0:print(j,nw,nt,n1,n2,ns,round(clock()-t,1),flush=True)
  if gcd(w,small)>1:continue
  n=(w-1)*c
  P=(n-c+1)*(n+c)
  if gcd(P*P-1,small)>1:continue
  nt+=1
  if not test(w):continue
  n1+=1
  if not test(P-1):continue
  n2+=1
  if not test(P+1):continue
  ns+=1
  ok=validate(w,c,word,U,M)
  print('candidate',ok,j,round(clock()-t,1),flush=True)
  if ok==True:
   result=dict(U=U,X=X,word=word,c=c,j=j,w=w,P=P,n=n,mf=mf)
   (ROOT/'found_chain.json').write_text(json.dumps(result,indent=2))
   print('success',len(str(w)),len(str(n)),len(str(P)),w,flush=True)
   break
  if j>10**12:break
