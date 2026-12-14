from dhr_cov import *
def pp(v,u,g=500):
    r=1+(u-1)*(np.arange(g)+.5)/g
    ww=(u-1)/g/r
    c2=np.convolve(ww,ww)
    c3=np.convolve(c2,ww)
    f2=f[np.rint(m*(v-r[0]*2-(u-1)*np.arange(2*g-1)/g)).astype(int)]
    F3=F[np.rint(m*(v-r[0]*3-(u-1)*np.arange(3*g-2)/g)).astype(int)]
    return c2@f2/f[round(v*m)],c3@F3/f[round(v*m)]
def fit(v,w,u,lim=True,g=.999):
    t=2*v/g/(v-w)
    r=1-u/(v-w)
    T=5-t
    if t>=3 and lim: return (100,0,0)
    bds=[]
    for a in range(1,20):
        for b in range(1,a+1):
            bound=b*r+max(a*r-T,0)
            if lim:bound=min(bound,max(4-t,a*r)+max(4-t,b*r)-T)
            bds.append((bound/(a*b),(a+b-2)*.5))
    lower,upper=pp(v,u)
    # max c*lo - d*hi with c <=b+A*d
    ds=np.linspace(0,.65,401)
    arr=np.array(bds)
    cs=np.min(arr[:,0,None]+arr[:,1,None]*ds[None,:],axis=0)
    score=cs*lower-ds*upper
    i=score.argmax()
    return R(v,w,2/g)-score[i],cs[i],ds[i]
for lim in [False,True]:
    for v in [8,8.5,8.8,9,9.3,9.5,10,10.5]:
        best=min((fit(v,w,u,lim)[0],w,u) for w in np.arange(1.7,3.01,.1) for u in np.arange(1.3,2.4,.1) if v-3*u>1)
        print(lim,v,best,fit(v,best[1],best[2],lim))
