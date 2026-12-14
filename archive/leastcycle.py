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
 r=np.zeros(a,dtype=np.int16)
 for b in ps:
  u=(b+1)//6
  for s in (u,b-u):
    w=r[s::b]
    w[w==0]=u
 v=np.arange(a,dtype=np.int32)
 dst=(v-r.astype(np.int32))%a
 for j in range(31):
    dst=dst[dst]
    if np.all(r[dst]==0):break
 print(p,a,np.sum(r==0),j,np.sum(r[dst]>0))
 if j==30:
    start=int(dst[np.argmax(r[dst])])
    x=start
    k=0
    while not k or x!=start:
      if k<30:print(x,r[x],end='  ')
      x=(x-int(r[x]))%a
      k+=1
    print(k)
