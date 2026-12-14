from w3 import *
from math import comb,factorial
from functools import lru_cache as memo
@memo(None)
def cost(step,bs,gs,level,tc=3.,pwr=1):
    # optimize over t
    U=(level-np.arange(step)/step).clip(min=.00001)
    def costs_at(t):
        return F0(np.maximum(.00001,U-bs*t)/gs)*F0(t)
    best=costs_at(U/(2*bs))
    for t in np.arange(2.5,6.1,.1):
        best=np.minimum(best,costs_at(t))
    # wide: fixed G sieve r=.08 and H condition up to .999
    if pwr==1:
        return best
    return np.minimum(best,F0(U/bs)*F0(.08/gs))
@memo(None)
def density(step,lo,hi,m):
    v=np.zeros(step)
    v[0]=1
    for i in range(1,m+1):
        vv=np.zeros(step)
        c=np.cumsum(v)
        vv[lo:]=c[:-lo]
        if hi<step:vv[hi:]-=c[:-hi]
        vv[1:]*=i/np.arange(1,step)
        v=np.maximum(vv,0)
    return v
@memo(None)
def helper(step,bs,gs,level,opt):
    return cost(step,bs,gs,level,pwr=opt)
def combine(v1,v2):
    if len(v1)*len(v2)>1e6:
        L=max(len(v1),len(v2))
        return np.maximum(0,np.fft.irfft(np.fft.rfft(v1,n=2*L)*np.fft.rfft(v2,n=2*L),n=2*L)[:L])
    return np.convolve(v1,v2)
def part(k,ds=.003,bs=.02,gs=.17,step=2000,level=.999,opt=1,detail=False,adaptive=False):
    # j factors ds..bs, m ≥bs selected from remaining k-j
    d=round(ds*step)
    b=round(bs*step)
    assert d>0 and b>d
    total=0
    best=100.
    main=np.minimum(50.,helper(step,bs,gs,level,opt))*ds/bs
    main0=helper(step,ds,gs,level,opt)
    p0=np.arange(step)/step
    n0=floor(level*step)-1
    tails=[]
    for j in range(k):
        vv=density(step,d,b,j)/factorial(j)
        if j*b>=n0:break
        tail=np.dot(vv,main0)
        if total+tail < best:
            best=total+tail
            stop=j
        if adaptive: rr=np.full(step,np.inf)
        cur=(np.inf,0,0.)
        # when j exact, if x=sum v factors use alpha adaptive so constraint U=x+Y<alpha
        for m in range(0,(k-j+1)//2+1):
            # if 2m/L>1 skip
            if (j*d+(2*step-j*d)*m/(k-j))>=n0-1:break
            v2=density(step,b,step,m)/factorial(m)/comb(k-j,m)
            # upper weighted sum E (alpha-U)+/E(alpha-U)
            if m==0:
                if adaptive:rr[:j*b+1]=main[:j*b+1]
                cur=(float((vv*main).sum()),m,0.)
                continue
            if adaptive:
                for a in range((2*step*m)//(k-j)+1,n0+1,3):
                    # correlation over sum x. 
                    fx=combine(((a/step-p0)*main)[:a][::-1],v2)[:a][::-1]
                    x=p0[:a]
                    denom=(a/step-x-(2-x)*m/(k-j))
                    rr[:a]=np.minimum(rr[:a],np.where(denom>0,fx/np.maximum(denom,1.e-6),np.inf))
                continue
            for a in [n0-1]:
                denom=(a/step-p0-(2-p0)*m/(k-j))
                if denom[j*b]<=0:continue
                xx=combine(vv/np.maximum(denom,.0001),v2)[:step]*main
                tot=np.cumsum(xx)
                w=np.cumsum(tot)/step
                # uniform alpha n0
                cur=min(cur,(float(w[a-1]),m,round(a/step,4)))
        if adaptive:cur=(float((vv*rr).sum()),0,0)
        if detail:print(j,round(tail,6),*[round(i,6) for i in cur],flush=True)
        total+=cur[0]
    if detail:print('best',best,stop)
    return best,stop

if __name__=="__main__":
 for delta in [.003,.004,.002]:
    for k in range(10,17):
        r=min((*part(k,delta,b,.175,2000),round(b,3)) for b in np.arange(.006,.069,.002))
        print(delta,k,*r,flush=True)
