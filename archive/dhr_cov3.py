from dhr_cov import *
from functools import lru_cache
@lru_cache(maxsize=400)
def pp(v,u,g=300):
    r=1+(u-1)*(np.arange(g)+.5)/g
    ww=(u-1)/g/r
    f2=f[np.rint(m*(v-r[0]*2-(u-1)*np.arange(2*g-1)/g)).astype(int)]
    F3=F[np.rint(m*(v-r[0]*3-(u-1)*np.arange(3*g-2)/g)).astype(int)]
    return r,ww,f2,F3
def cv(v,w,u,g=300,coef=1):
    r,ww,f2,F3=pp(v,u,g)
    h=ww*(1-coef*r/(v-w))
    c2=np.convolve(h,h)
    c3=np.convolve(c2,h)
    return c2@f2/f[round(v*m)],c3@F3/f[round(v*m)]
@lru_cache(maxsize=1000)
def fitcoef(v,w,lim=False,g=.999,K=800):
    t=2*v/g/(v-w)
    r=1-1/(v-w)
    T=5-t
    if t>=3 and lim: return None
    bds=[]
    def pair(x):
        k=np.floor(x/r)
        return k*r*x-k*(k+1)/2*r*r
    vv=sorted(set([r*i for i in range(1,21)]+[T,4-t]))
    for a in vv:
        for b in vv:
            if b>a:continue
            bound=b+max(a-T,0)
            if lim: bound=min(bound,max(4-t,a)+max(4-t,b)-T)
            bds.append((bound/(a*b),pair(a)/a+pair(b)/b))
    ds=np.linspace(0,.35,K)
    arr=np.array(bds)
    cs=np.min(arr[:,0,None]+arr[:,1,None]*ds[None,:],axis=0)
    return cs,ds,R(v,w,2/g)
def fit(v,w,u,lim=True,g=.999):
    co=fitcoef(v,w,lim,g)
    if co is None:return (100,0,0)
    cs,ds,r=co
    lo,hi=cv(v,w,u)
    score=cs*lo-ds*hi
    i=score.argmax()
    return r-score[i],cs[i],ds[i]
if __name__=="__main__":
 for lim in [False,True]:
    for v in [8,8.5,8.8,9,9.3,9.5,10,10.5,11]:
        best=min((fit(v,w,u,lim)[0],w,u) for w in np.arange(1.7,3.01,.05) for u in np.arange(1.3,3.35,.05) if v-3*u>1)
        print(lim,v,best,fit(v,best[1],best[2],lim))
