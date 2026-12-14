from math import gcd
import numpy as np
from itertools import product
from functools import reduce
import sys
a=1
ps=[]
for p in range(5,32):
 if any(p%d==0 for d in range(2,p)):continue
 a*=p
 if a>int(sys.argv[1]): break
 ps.append(p)
 r=np.zeros(a,dtype=np.int8)
 for b in ps:
  u=(b+1)//6
  for s in (u,b-u):
    w=r[s::b]
    w[w==0]=u
 d=0;ed=-1
 depths=np.zeros(a,dtype=np.int32)
 for i in range(a):
  if r[i]:
    depths[i]=r[i]+depths[i-int(r[i])]
    if depths[i]>d: d=int(depths[i]); ed=i
 i=ed;m=[]
 while r[i]:
    q=int(r[i])
    v=next(v for v in (6*q-1,6*q+1) if i%v in (q,v-q))
    m.append(v)
    i-=q
 print(p,a,np.sum(r==0),d,'goal',(p*p-1)//6,len(m),m[:60])
