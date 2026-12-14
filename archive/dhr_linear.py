from math import *
import numpy as np
Q=20000
xx=np.arange(0,12*Q+1)/Q
M=2*exp(np.euler_gamma)
F=np.ones_like(xx)*M
f=np.zeros_like(xx)
for i in range(2*Q+1,len(F)):
    L=xx[i-Q];l=xx[i-Q-1]
    F[i]=F[i-1]+(f[i-Q]/L+f[i-Q-1]/l)/(2*Q)
    f[i]=f[i-1]+(F[i-Q]/L+F[i-Q-1]/l)/(2*Q)
F[1:]/=xx[1:];f[1:]/=xx[1:]
def g(a,x):
    return np.interp(x,xx,a)
def test(a=1.,gamma=None,debug=False):
    if gamma is None:gamma=a/6
    v=g(f,a/gamma)
    us=np.linspace(gamma,.5,2001)
    def x1(u):
        t=np.linspace(gamma,u,1001)
        return gamma*np.trapezoid((u-t)*g(f,(a-u-t)/t)/t/t,t)/u
    x=np.trapezoid([x1(u) for u in us],us)
    y=np.trapezoid((1-2*us)*gamma*g(F,(a-us)/us)/us/us +g(F,(a-us)/gamma),us)
    u=np.linspace(.5,1.-1.e-7,2001)
    z=np.trapezoid((1-u)*g(F,(a-u)/gamma)/u,u)
    if debug:print(a,gamma,v,x,y,z,v+x-y-z)
    return v+x-y-z
if __name__=="__main__":
    for a0 in (1.00001,1.001,1.01,1.02,1.03,1.04,1.05,1.06,1.07,1.1):test(a0,debug=True)
