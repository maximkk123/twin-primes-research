from backtool import back
from math import gcd
for h,b in [(1,1),(1,3),(1,5),(2,3),(2,8),(3,5),(4,5),(1,8),(1,9),(1,11),(1,15),(1,24),(1,7),(2,5),(1,4),(1,2),(4,8),(5,7)]:
    z=[]
    for t in range(1000,13000):
        if (t*t-1)%b!=0:continue
        d=(t*t-1)//b
        if (h*d+t)%2 or gcd(h,b)>1:continue
        if gcd(b,h)!=1:continue
        z.append(back(t,d*h,1000))
        if len(z)>=450:break
    print(h,b,len(z),[sum(r>k for r,l in z) for k in [1,2,3,5,10,20,50,100,200,500,999]],max(z,default=None),max([l for r,l in z],default=0),flush=True)
