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
def R(v,w,h=4/.999):
    ix=round(m*v); k=round(m*w)
    sel=np.arange(k,ix-m+1)
    g=F[sel]*(1/(v-x[sel])-1/(v-w))
    return h*v/(v-w)+2/f[ix]*np.trapezoid(g,dx=1/m)
def co(v,w):
    r=np.linspace(1,(v-B)-1,601)
    g=(1/r-1/(v-w))
    arr=f[np.maximum(np.rint(m*(v-r[None,:]-r[:,None])).astype(int),0)]
    lo=np.trapezoid(np.trapezoid(arr*g[:,None]*g[None,:],x=r),x=r)/f[round(m*v)]
    t=2*v/.999/(v-w)
    top=(2*v/.999-1/(1000))//1*(1-1/(v-w))
    c=(2*top-(5-t))/top**2
    c2=(3-t)/(4-t)**2
    return lo, c, c2, R(v,w,h=2/.999)-lo*min(c,c2)
if __name__=="__main__":
 for v in [8,8.5,9,9.5,10,10.5,11]:
    print(v,co(v,2.5))
