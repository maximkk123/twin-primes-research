from w3 import *
def gen(step,s,legs=9):
    u_all=[]
    total=round(step*2.002)
    for k in range(3,min(legs+1,total//s+1)):
        def visit(t,rem,pr,lis):
            if rem<=0:
                u_all.append(lis+[step]*(legs-k))
            elif t>=rem*pr:
                if rem==1:
                    visit(0,0,pr,lis+[min(t,step)])
                    return
                for j in range(pr,min(t//rem,step)+1):
                    visit(t-j,rem-1,j,lis+[j])
        visit(total,k,s,[])
    return np.array(u_all)/step

def bound(step=40,s=.175,lim=1.067,legs=8,detail=True):
    us=gen(step,round(s*step),legs)
    bs=np.minimum(us,1-us)
    diff=np.where(us[:,0]<.5,1-2*us[:,0],0)+bs.sum(axis=1)-1
    diffs=[]
    center=lim-2*s
    for i,j in cb(range(us.shape[1]),2):
        l=us[:,i];r=us[:,j]
        d=np.clip(bs[:,j]-l,0,None)
        d[l+r>=center]=0
        diffs.append(d)
    m=np.array(diffs)
    if detail:print('raw',s,len(us),np.min(diff-m.sum(axis=0)))
    for cap in [.2,.18,.16,.14,.12,.10,.08,.07,.06,.05,.04,.03]:
        loss=diff-np.minimum(m,cap).sum(axis=0)
        if detail:print(s,cap,round(loss.min(),5),us[loss.argmin()],(m[:,loss.argmin()]>0).sum())
        if loss.min()>-1.e-9:return cap
if __name__=="__main__":
    for sig in [.15,.175,.2]:
        print(sig,bound(step=40,s=sig))
