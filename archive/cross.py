from math import gcd,lcm
def rootpair(m):
 for c in range(4,m-1,2):
    if gcd((c-1)*(c+1),m)>c+1 and gcd(c*(c-2),m)>1:
        yield c,gcd(c*c-1,m),gcd(c*(c-2),m)
def example(m):
 for c,d,f0 in rootpair(m):
    if any((c-1-r)%f==0 for f in [3] for r in []) : continue
    for f in range(3,f0+1,2):
        if f0%f:continue
        for t in range(m):
            if gcd(c-t,c*c-1,m)!=d:continue
            R=t-1;tests=[]
            for g in range(1,2*int(d**.5)+3):
                e=gcd(c+f-1-R,(c+f-1)**2-1,m)
                if e==f:return c,d,f,g,t
                if gcd(c-R,c*c-1,m)>1:break
                R-=1
if __name__=="__main__":
 for m in range(3,350,2):
    x=example(m)
    if x:print(m,x)
