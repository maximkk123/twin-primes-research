from wlp import *
from math import comb
from itertools import combinations as cb

def build(v,q,maxdeg=2,ends=8,lower=True,estimate=True,cross=True,optimistic=False):
    a=[None]+[gen(v,i,q) for i in range(1,ends)]
    n=(v-2)*q
    h=[];g=[]
    # all q-grid tuples
    for tot in range(7,ends+1):
        for i in range(1,tot//2+1):
            j=tot-i
            h.append(np.repeat(a[i],len(a[j]),axis=0))
            g.append(np.tile(a[j],(len(a[i]),1)))
    U=np.concatenate(h,axis=0).astype(float)
    V=np.concatenate(g,axis=0).astype(float)
    nr=len(V)
    # features by tuple and opposite choices
    cols=[];cs=[];names=[]
    for i,c in enumerate(costs(v,q)):
        cols.append(U[:,i]+V[:,i])
        cs.append(c)
        names.append((1,(i,),()))
    # integrate hats factors by discrete convolution 
    sub=28
    steps=q*sub
    t=1+np.arange(n*sub+1)/steps
    hats=np.maximum(0,1-np.abs((t[:,None]-1)*q-np.arange(n)))/t[:,None]/steps
    hats[0,:]*=.5
    def add(us,vs):
        nr=len(us)+len(vs)
        r=v-nr-sum(us+vs)/q
        if r<1-1.e-9:return
        if not optimistic and r-nr/q<1-1.e-9:return
        arr=np.array([1.])
        for i in us+vs:
            arr=np.convolve(arr,hats[:,i])
        arg=v-nr-np.arange(len(arr))/steps
        low=arg>=1
        z=np.rint(arg[low]*m).astype(int)
        f0=arr[low]@f[z]/f[round(v*m)]
        F1=arr[low]@F[z]/f[round(v*m)]
        norm=1
        for indices in [us,vs]:
            for i in set(indices): norm/=mathfac(indices.count(i))
        if us!=vs:norm*=2
        # exact combinatorial feature
        def ft(h,k):
            out=np.ones(len(U))
            for x0,M in zip([h,k],[U,V]):
                for i in set(x0):
                    for j in range(x0.count(i)):out*=(M[:,i]-j)/(j+1)
            return out
        base=ft(us,vs)
        if us!=vs:base+=ft(vs,us)
        if f0>1.e-10:
            cols.append(-base)
            cs.append(-f0*norm)
            names.append((-1,us,vs))
        if lower:
            cols.append(base)
            cs.append(F1*norm)
            names.append((1,us,vs))
    from math import factorial as mathfac
    for deg in range(2,maxdeg+1):
        for n1 in range((deg+1)//2,deg+1):
            if not cross and n1<deg:continue
            n2=deg-n1
            for us in combinations_with_replacement(range(n),n1):
                for vs in combinations_with_replacement(range(n),n2):
                    if n1>n2 or us>=vs:
                        add(us,vs)
    return np.array(cols).T,np.array(cs),names,U,V
def solve(problem,dbg=0,penalty=1,ret=False):
    AA,c,names,U1,V1=problem
    A=AA-c
    R,N=A.shape
    # max sum configs y s.t. A^T y <= 1. if negative game value use positive shift
    w=np.ones(N)/N
    picked=[]
    A=np.ascontiguousarray(A)
    rng=np.random.default_rng(42)
    picked=list(rng.choice(R,min(20,R),replace=False))
    for it in range(250):
        z,w,prob=game(A[picked],tol=1.e-8)
        best=A@w
        if dbg:print(it,len(picked),z,best.min(),(w*c).sum(),flush=True)
        if best.min()>z-2.e-7:break
        ix=np.argpartition(best,10)[:10]
        # add 8 worst
        picked.extend(int(i) for i in ix if best[i]<z-1.e-7)
        if len(picked)>3*N+80:picked=[p for p,wt in zip(picked,prob) if wt>1.e-8]+picked[-10:]
    if ret:return z,w,[(names[i],round(w[i],6)) for i in range(len(w)) if w[i]>1.e-6]
    print(R,N,it,z,best.min(),best.min()+c@w,c@w,flush=True)
    return z
if __name__=="__main__":
    for deg in [2,3]:
        for v in [8,9,10,11,12]:
            print('test',v,deg,flush=True)
            pr=build(v,1,deg,ends=8,optimistic=False)
            solve(pr)
