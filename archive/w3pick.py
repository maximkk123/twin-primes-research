from w3enhance import *
from w3part import density,helper
def jprice(k=15,ds=.003,gs=.17,step=20000,level=.999,mode=1):
    d=round(ds*step)
    U=np.arange(step)/step
    opts=helper(step,ds,gs,level,mode)
    ret=(np.inf,0,0)
    for m in range(3,(k+1)//2):
        v=density(step,d,step,m)/factorial(m)/comb(k,m)
        a=np.cumsum(np.cumsum(v*opts))/step
        i0=ceil(2*m*step/k)
        j=round(.98*step)
        a=a[i0:j]/((U[i0:j]+1/step)-2*m/k)
        if len(a):ret=min(ret,(float(np.min(a)),int(m),round(float((i0+1+np.argmin(a))/step),6)))
    return ret
def extralevel(a,s,d=0.,mode=0,nn=300):
    v=np.linspace(s,.5,nn+1)
    t=((v[1:]+v[:-1])/2)[:,None]
    u=np.linspace(s,.81,nn+1)
    p=((u[1:]+u[:-1])/2)[None,:]
    diff=(np.minimum(p,1-p)-t).clip(min=0)
    co=f0(((a-t-p)/s).clip(min=.001))/t/p
    cm=f0(((a-t-p)/t).clip(min=.001))*s/t/t/p
    def val(c):return float((c*(co-cm)).mean()*(.5-s)*(.81-s))
    caps=s*(t+p)/(2.003-s)
    if mode==1:caps=d
    elif mode==2:caps=np.maximum(0,(t+p-d)*s/(2.003-s-2*d))
    return val(np.minimum(diff,caps))

if __name__=="__main__":
 for delta in [.002,.0025,.003,.0035,.004,.0045,.005]:
    for s in [.15,.155,.16,.165,.17,.175]:
        m=enhanced(delta,np.float64(s),level=1.08215,rr=.083,b0=.999,nn=70)
        ex=extralevel(1.08215-5.3*delta,s)
        pp=jprice(15,delta,s)
        print(delta,s,*[round(x,6) for x in [m,ex,m+ex,pp[0],m+ex-pp[0]]],pp[1:],flush=True)
