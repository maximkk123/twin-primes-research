from w3 import *

def dyn(k,ds=.003,gs=.17,step=2000,lev=.999,detail=False,widel=0.0,dt=2):
    # discretize ascending small primes by dyadic? exact upper via floor cells later
    y0=np.linspace(ds,1,step+1)
    # uniform grid
    s0=round(ds*step)
    um=ceil(.48*step)
    uv=np.arange(0,um+2)
    U=np.arange(0,step+1)
    x=uv/step
    x=x.clip(min=ds)
    bs=(2*step-U)[None,:]
    U0=lev-U/step
    # cost H root via s, G
    Fu=U0[None,:]
    vw=(x[:,None])
    upp=np.full((len(x),len(U)),np.inf)
    for t in np.arange(2.0,6.1,.1):
        rest=Fu-t*vw
        c1=F0(np.maximum(.001,rest)/gs)*F0(t)
        upp=np.minimum(upp,np.where(rest>0,c1,np.inf))
    # also s<2: iff rest<6t, optimal t=Fu/(2vw)
    c1=F0((Fu/2).clip(min=.0001)/gs)*F0((Fu/2).clip(min=.0001)/vw)
    upp=np.minimum(upp,np.where(Fu>0,c1,np.inf))*ds/vw
    u0=(np.arange(step+1)/step)
    # tail k-1 -> stop (cannot condition k)
    next=upp
    real=upp
    table=[]
    for m in range(k-1,-1,-1):
        # nodes at U, last t. integrate from t to upper v
        # next=cs[...], must cap p≤um? not always! U≥m·ds, v can grow to 2/(k-m)
        if m==k-1:
            next=upp
            continue
        # compute trapezoidal incl last
        b=np.floor((2*step-U)/(k-m)).astype(int)
        # forbid if b≥um+1
        arr=next[uv[:,None],np.minimum(U[None,:]+uv[:,None],step)]/vw/step
        arr[(U[None,:]+uv[:,None])>=step]=np.inf
        arr=np.where(uv[:,None]<=b[None,:],arr,0)
        v=np.cumsum(arr[::-1,:],axis=0)[::-1,:]-np.where(np.isfinite(arr),arr/2,0)
        v[:,b>um]=np.inf
        next=np.minimum(v,upp)
        if detail:print(m,next[s0,0],(v[s0]<upp[s0]).sum())
    return float(next[s0,0])

if __name__=="__main__":
 for d in [.002,.003,.004,.005,.0005]:
    for k in range(10,18):
        print(d,k,dyn(k,d,.17,1000),flush=True)
