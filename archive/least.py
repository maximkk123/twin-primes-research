from math import isqrt,log
import sys
import numpy as np
B=int(sys.argv[1]) if len(sys.argv)>1 else 200000
r=np.zeros(B+2,dtype=np.int32)
for q in range(1,2+isqrt(6*B+1)//6):
 for p in (6*q-1,6*q+1):
  if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
  for s in (-q,q):
    b=r[((p*p-1)//6+((s-(p*p-1)//6)%p))::p]
    b[b==0]=q
end=np.arange(B+2,dtype=np.int32)
deep=0
for n in range(2,B+1):
 end[n]=end[n-r[n]]
def show(x): 
 a=[]
 while r[x]:a.append((x,int(r[x])));x-=int(r[x])
 print('path',len(a),a[:10],a[-10:],'root',x)
loc=np.arange(B+1,dtype=np.int32)-end[:-1]
print('roots',sum(r==0)-2,'worst',max(loc))
show(int(np.argmax(loc)))
sizes=np.bincount(end)
ids=np.argsort(sizes)[-10:]
print('sizes',list(zip(ids,sizes[ids])))
for i in [3,5,7,9,11,13,15,17,19,21]:
 d=2**i
 if 2*d>B:break
 print(d,max(loc[d:2*d]),min(end[d:2*d]),max(r[d:2*d]))
