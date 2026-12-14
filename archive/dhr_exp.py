import numpy as np
from math import exp
m=10000
x=np.arange(0,14*m+1)/m
sig=x*x/(8*exp(2*np.euler_gamma))
A=5.35772744559446184227
B=4.26645028414864191641
F=np.ones_like(x)
f=np.zeros_like(x)
for i in range(2*m+1,6*m+1):
    sig[i]=(sig[i-1]/x[i-1]**2-(sig[i-2*m]/x[i]**3+sig[i-1-2*m]/x[i-1]**3)/m)*x[i]**2
F[1:]=1/sig[1:]
for i in range(int(B*m)+1,len(x)):
    f[i]=(f[i-1]*x[i-1]**2+(x[i]*F[i-m]+x[i-1]*F[i-m-1])/m)/x[i]**2
    if i>A*m:F[i]=(F[i-1]*x[i-1]**2+(x[i]*f[i-m]+x[i-1]*f[i-m-1])/m)/x[i]**2
print([(x[i],round(F[i],5),round(f[i],5)) for i in range(1000,len(x),5000)])
def R(v,w,h=4/.999):
    ix=round(m*v); k=round(m*w)
    sel=np.arange(k,ix-m+1)
    g=F[sel]*(1/(v-x[sel])-1/(v-w))
    return h*v/(v-w)+2/f[ix]*np.trapezoid(g,dx=1/m)
for v in [6,6.5,7,7.2,7.5,8,8.5,9,9.5,10,10.5,11,11.5,12,12.5,13,13.5,14]:
    print(v, min((R(v,w),w) for w in np.arange(.5,3.8,.05)))
