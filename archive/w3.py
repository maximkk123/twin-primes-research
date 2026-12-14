import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from math import *
from itertools import combinations as cb

R=12000
c=2*exp(np.euler_gamma)
xs=np.arange(0,R*26+1)/R
fs=np.zeros_like(xs);Fs=np.ones_like(xs)
for i in range(2*R+1,len(xs)):
    j=i-R
    fs[i]=fs[i-1]+.5*(Fs[j]/j+Fs[j-1]/(j-1))
    Fs[i]=Fs[i-1]+.5*(fs[j]/j+fs[j-1]/(j-1))
def f0(s):
    v=np.interp(s,xs,fs)*c/s
    return np.where(s>25,1,v)
def F0(s):
    v=np.interp(s,xs,Fs)*c/s
    return np.where(s>25,1,v)
def penalty(s):return 1-f0(s)/F0(s)
def margin(a,sigma,lam=0,b0=1.,nn=300,cut=.5,detail=False,full=True):
    # coords for physical log p measured relative to N
    t=3-2/b0 if b0<=1 else 1
    # scaling alpha=(1/(3b0-2)), slope times b0
    a/=b0
    sigma/=b0
    def f(x):return np.maximum(0,f0(x)-lam*F0(x))
    F=F0
    u0=np.linspace(sigma,cut,nn+1)
    u=(u0[1:]+u0[:-1])/2
    # general deduction base min(u,1-u), min correction max(1-2u,0)
    main=t*f(a/sigma)
    price1=np.mean(F((a-u)/sigma)+(1-2*u)*F((a-u)/u)*sigma/u**2)*(cut-sigma)
    v0=np.linspace(cut,1,nn+1)
    v=(v0[1:]+v0[:-1])/2
    price2=np.mean(F((a-v)/sigma)*(1-v)/v)*(1-cut)
    end=a-3*u
    end=np.maximum(u,np.minimum(end,1. if full else .5))
    p=u[:,None]+(end-u)[:,None]*(np.arange(nn)+.5)/nn
    start=u[:,None]
    p0=np.minimum(p,1-p)
    corr=sigma*np.mean(((p0-start).clip(min=0)/p*f((a-p-start)/start)).mean(axis=1)*(end-u)/u**2)*(cut-sigma)
    if detail:print(main,price1,price2,corr)
    return main-price1-price2+corr

if __name__=="__main__":
 for delta in [.0002,.001,.0015,.002,.0025,.003,.0035,.004,.0045,.005,.006,.007]:
  # target optimize margin at all sigma
  r=[]
  for sH in np.arange(4.2,6.51,.1):
   a=1.0825-delta*sH
   loss=penalty(sH)
   r+= [(margin(a,sigma,loss,.9999,80),round(sigma,3),round(sH,2),round(a,5),round(loss,7)) for sigma in np.arange(.115,.24,.005)]
  print(delta,max(r),flush=True)
