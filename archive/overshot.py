from math import gcd,isqrt
import sys
def flow(t,x,M,h):
 C=t+x
 bad=False
 overs=0
 cc=0
 s=[]
 R=0
 for u in range(t,t+h):
    e=gcd(C-u,u*u-1,M)
    if C%M<e-1:
       s.append((u,C%M,e,(u-C)%M))
    C+=1-e
    R+=e
    if gcd(C*C-1,M)==1:
      break
 return u+1,C%M,s,R
for m in map(int,sys.argv[1:]):
 from collections import Counter
 c=Counter()
 top=[]
 for a in range(m):
    t,z,s,r=flow(0,a,m,5*m)
    c[0,len(s)]+=1
    if len(s)>0:
       for u,C,e,h in s:
          c[1,h==0,u<m]+=1
          if u>=m or h!=0: top.append((a,t,z,s))
 print(m,c)
 for v in top[:5]:print(v)
