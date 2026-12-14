from w3 import *
from wlp import lp_max
def solve(step=40,level=1.067,sig=.175,tmax=.66,loss=0):
    sg=round(step*sig)
    sig=sg/step
    m=ceil(step*tmax)-sg
    n=step-sg
    def coeff(u):
        s=(level-u)
        return F0(s/sig)/u, F0(s/u)*sig/u**2
    pts=np.linspace(sig,1,n*100+1)
    w1,w2=coeff(pts)
    # upper envelope can allow all x>=0
    hat=(1-np.abs(step*pts[:,None]-np.arange(sg,step))).clip(min=0)
    hat[0,:]*=.5
    xcost=np.r_[w1@hat,w2@hat[:,:m]]/(step*100)
    U=[]
    for i in range(sg,2*step//3+1):
        for j in range(i,(2*step-i)//2+1):
            # if j <.5 and v forces >.5; no need consider all v if b decreasing from .5. check after
            for k in [min(step,2*step-i-j)]:
                row=np.zeros(n+m)
                for t in (i,j,k):
                    if t<step:row[t-sg]+=1
                if i-sg<m:row[i-sg+n]=1
                U.append(row)
    U=np.array(U)
    v,p,w=lp_max(U.T,b=xcost)
    b=w[:n];xx=np.r_[w[n:],np.zeros(n-m)]
    # validity if b at u>1 can vary minor. calculate min triples≥3
    mins=1.
    for i in range(sg,2*step//3+1):
      for j in range(i,(2*step-i)//2+1):
        lb=b[i-sg]+xx[i-sg]+b[j-sg]
        if i+j>step:lb+=b[j-sg:2*step-i-j-sg+1].min()
        mins=min(mins,lb)
    return 1-v,np.round(np.c_[np.arange(sg,step)/step,b,xx,b+xx],6),mins
if __name__=="__main__":
    for a in [1.061,1.067,1.082]:
        for sig in [.15,.175,.2,.225,.25]:
            v,w,ms=solve(80,a,sig)
            print(a,sig,v,ms,flush=True)
            if sig==.175 and a==1.067:print(w)
