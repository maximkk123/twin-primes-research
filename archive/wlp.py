import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from dhr_cov import *
from math import ceil
import numpy as np
from itertools import combinations_with_replacement
from functools import lru_cache

def lp_max(A, c=None, b=None,tol=1e-10,dbg=False):
    """Max c*x, A x<=b, x>=0; simple tableau."""
    R,N=A.shape
    if c is None:c=np.ones(N)
    if b is None:b=np.ones(R)
    mat=np.empty((R+1,N+R+1))
    mat[:R,:N]=A
    mat[:R,N:-1]=np.eye(R)
    mat[:R,-1]=b
    mat[R,:N]=-c
    mat[R,N:]=0
    base=np.arange(N,N+R)
    count=0
    while True:
        col=np.argmin(mat[R,:-1])
        if mat[R,col]>=-tol:break
        ratios=np.divide(mat[:R,-1],mat[:R,col],out=np.full(R,np.inf),where=mat[:R,col]>tol)
        row=ratios.argmin()
        if ratios[row]==np.inf: raise ValueError('unbounded')
        base[row]=col
        mat[row]/=mat[row,col]
        vv=mat[:,col].copy();vv[row]=0
        # exact zero in pivot
        mat-=np.outer(vv,mat[row])
        count+=1
        if count>5000:raise ValueError('iteration')
    vals=np.zeros(N+R)
    vals[base]=mat[:R,-1]
    if dbg:print('lp',R,N,count,mat[-1,-1],np.max(A@vals[:N]-b))
    return mat[-1,-1],vals[:N],mat[-1,N:-1]

def game(A,tol=1e-10,dbg=False):
    # max weights sum=1 guaranteeing any config dot >=z. dual
    d=abs(A.min())+1
    val,dist,w=lp_max((A+d).T,dbg=dbg,tol=tol)
    return 1/val-d,w/val,dist/val

def gen(v,k,q,top=None,cap=0):
    # A=2v, exactly k, vals >=1. 
    if top is None:top=v-1
    size=round((top-1)*q)
    res=set()
    a=np.zeros(size,dtype=int)
    def go(t,n,lo):
        if not n:
            if t==0:res.add(tuple(a))
            return
        if t>=n*(size+q):res.add(tuple(a))
        if n==1:
            if t<lo:return
            if t<q+size:
                a[t-q]+=1
                res.add(tuple(a))
                a[t-q]-=1
            return
        for j in range(lo,min(q+size,t//n+1)):
            a[j-q]+=1
            go(t-j,n-1,j)
            a[j-q]-=1
    # the algorithm when t>=n*(size+q) also generates configurations with smaller weights; nonmonotone may matter
    go(round(2*v*q),k,q)
    return np.array(sorted(res),dtype=np.int16)
def costs(v,q,top=None):
    if top is None:top=v-1
    size=round((top-1)*q)
    n=round(v*m)
    r=np.arange(m,round(m*top)+1)/m
    idx=np.rint((v-r)*m).astype(int)
    return np.array([2*np.trapezoid(F[idx]*np.maximum(0,1-abs(q*(r-1)-i))/r,dx=1/m)/f[n] for i in range(size)])
def singles(v,q):
    ll=[gen(v,k,q) for k in (3,4,5)]
    # direct max sum configurations i.e dual min weight cover
    r=len(ll[0][0])
    w=np.maximum(0,1-(np.arange(r)/q+1)/(v-1.3));w/=7-4*v/(v-1.3)
    c=costs(v,q)
    constraints=[]
    for it in range(500):
        mins=[a[(a@w).argmin()] for a in ll]
        add=[mins[2],mins[0]+mins[1]]
        if it and min(x@w for x in add)>1-1.e-9:break
        constraints.extend(add)
        ans,dist,w=lp_max(np.array(constraints).T,b=c)
    return ans,w,c,[np.min(a@w) for a in ll],it

if __name__=="__main__":
    for v in [6,7,8,9,10,11,12,13]:
        ans,w,c,mms,t=singles(v,2)
        print(v,ans,np.round(w,3),mms,t,flush=True)
