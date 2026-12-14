from backtool import back
from math import gcd
for h,b in [(2,3),(4,5),(1,8),(2,5),(5,8),(9,16),(2,9),(8,9),(9,32),(3,16)]:
    z=[]
    for j in range(1,151):
        a=h*(j*j-1)//b
        if (j*j-1)%b!=0 or (a+j)%2 or (j*j-1)//b%2==0 and j!=1:continue
        z.append((j,a,*back(-j,a,500)))
    print(h,b,z[:20],flush=True)
