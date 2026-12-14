from w3 import *

def enhanced(delta=.004,sigma=.17,b0=.9999,level=1.0828,rr=.0830,nn=240,single=0.,detail=False):
    # physical atomic upper and lower maximize over H fractions
    t=3-2/b0 if b0<=1 else 1
    hs=np.arange(3,min((rr-.00001)/delta,8),.05) if not single else np.array([single])
    levels=(level-hs*delta)/b0
    sigma/=b0
    ft=f0(hs)
    Ft=F0(hs)
    def f(u,v):
        x=(levels-u[...,None])/v[...,None]
        return np.maximum(0,(f0(x)*Ft-F0(x)*(Ft-ft)).max(axis=-1))
    def F(u,v):
        x=(levels-u[...,None])/v[...,None]
        return (F0(x)*Ft).min(axis=-1)
    main=t*f(np.array(0),np.array(sigma))
    u0=np.linspace(sigma,.5,nn+1)
    u=(u0[1:]+u0[:-1])/2
    price1=np.mean(F(u,np.array(sigma))+(1-2*u)*F(u,u)*sigma/u**2)*(.5-sigma)
    v0=np.linspace(.5,1,nn+1)
    v=(v0[1:]+v0[:-1])/2
    price2=np.mean(F(v,np.array(sigma))*(1-v)/v)*.5
    end=np.maximum(u,np.minimum(levels.max()-3*u,1-u))
    p=u[:,None]+(end-u)[:,None]*(np.arange(nn)+.5)/nn
    start=u[:,None]
    p0=np.minimum(p,1-p)
    corr=sigma*np.mean(((p0-start).clip(min=0)/p*f(p+start,start)).mean(axis=1)*(end-u)/u**2)*(.5-sigma)
    if detail:print(main,price1,price2,corr)
    return main-price1-price2+corr

if __name__=="__main__":
 for level in [1.0828,1.0618]:
    for delta in [.0002,.001,.002,.003,.004,.005,.006,.007,.008,.009,.010,.011,.012]:
        r=[]
        for sig in np.arange(.15,.239,.01):
            r.append((round(enhanced(delta,np.float64(sig),level=level,rr=level-1,b0=.999,nn=40),6),round(sig,3)))
        print(level,delta,*max(r),flush=True)
