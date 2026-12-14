from math import gcd,sqrt
def options(c,lo=1):
    for h in range(lo,int((c+2)**2)+1):
        for b in range(h+1,int(h*(c+2)**2)+1):
            if gcd(h,b)>1:continue
            u=sqrt(b/h)
            for z in range(2,int((u-1+c)*u/2)+2):
                v,m=divmod(z*z-1,b)
                if m or v%2==0 or (v*h-z)%2:continue
                s=(2*z)/u-u+1
                if s<=c+1e-10 and s>=u-1-1e-10:
                    yield s,h,b,z,v,h*v-z
print(sorted(options(6))[:60])
