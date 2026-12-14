from dhr_cov3 import *
def optimal(v,w,u,lim=True,g=.999,K=800):
    t=2*v/g/(v-w)
    r=1-1/(v-w)
    r0=1-u/(v-w)
    T=5-t;B=4-t
    if t>=3 and lim: return (100,0,0)
    # weight h = r_i - b on [1,u]. For each a=count, q = sum r_i in [a*r0,a*r].
    lower,upper=pp(v,u,400)[2:]
    rr,ww,_,_=pp(v,u,400)
    bds=[]
    def pair(x,a,rp,r0p):
        k=min(a,np.floor((x-a*r0p)/(rp-r0p)+1e-8))
        rest=x-k*rp-(a-1-k)*r0p
        return (x*x-k*rp**2-rest**2-(a-1-k)*r0p**2)/2
    pts=set()
    for a in range(1,21):
        for c in [T,B]+[k*r+(a-k)*r0 for k in range(a+1)]:
            if a*r0<=c<=a*r:
                pts.add((a,c))
    # Instead use linear lower p2 via count given h and weight equal.
    results=[]
    for b in np.linspace(0,r0,12):
        if r0-b<0:continue
        sort=[]
        for a,x in pts:
            z=x-a*b
            if z<1e-7: continue
            p=pair(z,a,r-b,r0-b)
            sort.append((x,z,p/z))
        X,H,P=np.array(sort).T
        X1=X[:,None];X2=X[None,:]
        alpha=np.maximum(X1+X2-T,np.minimum(X1,X2))
        if lim:alpha=np.minimum(alpha,np.maximum(B,X1)+np.maximum(B,X2)-T)
        alpha/=H[:,None]*H[None,:]
        beta=P[:,None]+P[None,:]
        h=ww*(1-rr/(v-w)-b)
        pair0=np.convolve(h,h)
        lo=pair0@lower/f[round(v*m)]
        hi=np.convolve(pair0,h)@upper/f[round(v*m)]
        def gain(d):
            c=np.min(alpha+d*beta)
            return c*lo-d*hi,c
        left=0;right=.3/(r-b)**3
        for j in range(18):
            l=(left*2+right)/3;r1=(left+right*2)/3
            if gain(l)>gain(r1):right=r1
            else:left=l
        gain0,c=gain(left)
        results.append((R(v,w,2/g)-gain0,c,left,b))
    return min(results)
if __name__=="__main__":
 for v,w,u in [(9.3,2.2,2.75),(9,2.2,2.65),(9,2.5,2.6),(10,2.4,2.95),(9.5,2.4,2.8),(9.3,2.4,2.75)]:
    print(v,w,u,optimal(v,w,u))
