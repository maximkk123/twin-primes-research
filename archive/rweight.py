from math import *
import bisect
def reg(R=150, B=.72, y=.7, c=.8, jlim=70,fl=1.89, show=True,v=0,s=1,plist=True):
 def h(x):
    return max(fl, x+(c if not v else c*exp(-v*x)))
 def h0(q): return h(log(q))
 def ok(q):return not plist or q%8==0 or q%2
 Q=[i for i in range(3,R) if ok(i)]+[i for i in range(R,1001) if ok(i)]
 rt=len([q for q in Q if q<R])
 while Q[-1]<1e20: Q.append(1.015*Q[-1])
 heights=[h0(q) for q in Q]
 W=[1/(y*hh+B) for hh in heights]
 def calc(k=0,mode=0,init=[],target=0,printseq=False,end=1):
    if mode==0:
        l=1/Q[k]; a=1/heights[k];m=k+1
        L=W[k+1];U=L+.25
    else:
        l=target;a=0;m=(init[-1] if init else 0)
        L=0;U=2
    if mode==1 and init: 
        a=sum(1/heights[i] for i in init)
        l-=sum(1/Q[i] for i in init)
    def mass(z,prt=False):
        nonlocal a
        rem=l;ll=m;seq=[]
        for j in range(jlim):
            hi=len(Q);lo=ll
            while lo<hi:
                i=(lo+hi)//2
                if W[i]+(a+j/heights[i])/heights[i]>=z:lo=i+1
                else: hi=i
            if lo==len(Q):break
            rem-=1/Q[lo]
            if prt:seq.append((int(Q[lo]),round(rem,5)))
            if rem<=0:break
            ll=lo
        if prt: print(seq[:14])
        return rem
    for _ in range(17):
        z=(L+U)/2
        if mass(z)>0:L=z
        else:U=z
    if printseq:mass(L,True)
    return L
 for i in range(rt-1,-1,-1):
    W[i]=max(W[i+1],calc(i))
 if show:
    for i in range(min(25,len(Q))): print(Q[i], round(heights[i],3),round(W[i],6),round(1/W[i]/heights[i],4))
    for l in [.33333,.4,.45,.49,.5]:
       print(l,'lower',calc(0,1,[],l,printseq=True))
       for i in range(min(6,len(Q))): print('first',Q[i], round(max(W[i],calc(0,1,[i],l)),5), end=' ')
       print()
 return Q,heights,W
if __name__=='__main__':reg()
