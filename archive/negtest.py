from math import gcd,isqrt
from collections import Counter
from backtool import back
def cases(K,H):
    for a in range(1,isqrt(H)+1):
        for c in range(a+1,(K+4)*a+1):
            if gcd(a,c)>1 or (a*c)%2 or (c%2==0 and c%4!=0):continue
            u=c/a
            for z in range(max(1,int(u*(u-1))-2),int(u*(u-1+K)/2)+3):
                if z<=1:continue
                div,rem=divmod(z*z-1,c*c)
                if rem or not div%2:continue
                x=a*a*div
                if (x-z)%2:continue
                yield a,c,z,x
def test(K,H,lim=1000):
    st=[]
    for a,c,z,x in cases(K,H):
        count,cm=back(-z,x,lim)
        st.append((count,cm,a,c,z,x))
    print(K,H,len(st),sorted(st,reverse=True)[:12],flush=True)
if __name__=="__main__":
    for K,H in [(10,100),(30,100),(100,100),(300,300),(1000,1000)]:
        test(K,H)
