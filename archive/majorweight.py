from math import *
def mass(z,A=1/.7,B=.8,c=.8,q0=3,mode=1,v=0, b0=None,dbg=None):
 def W(t): return A*t/(1+B*t)
 if b0 is None:b0=q0
 f=1/(log(b0)+c*exp(-v*log(b0)))
 m=min(f,z/(A-B*z))
 if m<0:m=f
 seq=[m];s=m
 for j in range(2,500):
    u=m; l=0
    for _ in range(25):
        t=(l+u)/2
        if mode==1:x=s
        else:x=(2*s-seq[0]-(j-2)*t) if mode==2 else (2*s-seq[0]-seq[1]-(j-3)*t if j>2 else s)
        if W(t)+x*t<z:l=t
        else:u=t
    m=u;s+=m;seq.append(m)
    if m<.026:break
 if dbg:print([round(exp(1/t-c),2) for t in seq[:8]])
 return sum(exp(-1/t+c*exp(-v/t)) for t in seq)
def test(A=1/.7,B=1,c=.8,v=0,q0=3):
 for mode in [1,2,3]:
    for l in [.4,.45,.49,.5]:
       lo=0; hi=1.5
       for _ in range(20):
           z=(lo+hi)/2
           if mass(z,A,B,c,q0,mode,v)<l:lo=z
           else:hi=z
       print(mode,l,round(lo,6),end=' ')
       mass(lo,A,B,c,q0,mode,v,dbg=True)
if __name__=='__main__':test()
