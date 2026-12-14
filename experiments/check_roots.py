"""Independent integer checks for the changes of variables in Part Z."""
from math import gcd, lcm

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def add(a,b,j):
    return (a[0]+j*b[0], a[1]+j*b[1])

def center(e,f):
    norm=dot(e,e)
    return add(f,e,-((2*dot(e,f)+norm)//(2*norm)))

def gauss(e,f):
    D=det(e,f)
    while True:
        f=center(e,f)
        if dot(f,f)>=dot(e,e): break
        e,f=f,(-e[0],-e[1])
    points=[(i*e[0]+j*f[0],i*e[1]+j*f[1]) for i in (-1,0,1)
            for j in (-1,0,1) if i or j]
    a=max(p for p in points if dot(p,p)==dot(e,e))
    b=center(a,next(v for v in points if det(a,v)==D))
    assert dot(a,a)<=dot(b,b) and -dot(a,a)<=2*dot(a,b)<dot(a,a)
    return a,b

def exact(a,b):
    x,r=divmod(a,b)
    assert r==0
    return x

def verify(m,v,c,seen):
    D=1-4*c
    x,y=gauss((2*m,0),(2*v+1,2))
    assert det(x,y)==4*m
    def form(z):
        return exact(z[0]**2-D*exact(z[1],2)**2,4*m)
    a,d=form(x),form(y)
    b=form(add(x,y,1))-a-d
    assert b*b-4*a*d==D
    u,w=exact(y[1],2),exact(-x[1],2)
    assert gcd(u,w)==1 and a*u*u+b*u*w+d*w*w==m
    key=(a,b,d,u,w)
    assert key not in seen
    seen.add(key)
    assert x==(2*a*u+b*w,-2*w)
    assert y==(b*u+2*d*w,2*u)
    count=0
    for Q in range(1,20):
        if gcd(m,Q)>1:continue
        v0=v+m*((-v*pow(m,-1,Q))%Q)
        col=(2*v0+1,2)
        U,W=exact(det(col,y),4*m),exact(det(x,col),4*m)
        assert u*W-w*U==1 and 2*v0+1==2*a*u*U+b*(u*W+w*U)+2*d*w*W
        assert gauss((2*m,0),col)==(x,y)
        if not w:continue
        J=a*u+exact(b+1,2)*w
        assert w*v0==m*W-J
        # For h=1 the phase difference must be an integer.
        assert (v*pow(Q,-1,m)*Q*w - W*m+J)%(m*Q*w)==0
        W2=abs(w)
        while gcd(W2,Q)>1:
            W2//=gcd(W2,Q)
        V=Q*abs(w)//W2
        assert gcd(V,W2)==gcd(m,V)==gcd(u,W2)==1
        assert (m*W-J)%V==0 and (u*W-1)%W2==0
        assert (W - J*pow(m,-1,V)*W2*pow(W2,-1,V)
                  -pow(u,-1,W2)*V*pow(V,-1,W2))%(Q*w)==0
        count+=1
    return count

def check_roots():
    total=count=0
    # Both sides, small losses and discriminants of either sign.
    for c in set(list(range(-25,13,2))+[-24181,-24179,-28731,-28729]):
        seen=set()
        for m in range(1,241):
            for v in range(m):
                if (v*v+v+c)%m==0:
                    count+=verify(m,v,c,seen)
                    total+=1
    return total,count

def check_pairs():
    # Constant coefficient of the product of two centered indicators.
    count=0
    for r in range(1,14):
        for s in range(1,14):
            g,Q=gcd(r,s),lcm(r,s)
            for a in range(r):
                for b in range(s):
                    for j in range(g):
                        z=[(r*((l-a)%r==0)-1)*(s*((l+j-b)%s==0)-1) for l in range(Q)]
                        assert sum(z)==r*s*((j+a-b)%g==0)-Q
                        assert sum(map(abs,z))<=4*r*s
                        count+=1
    return count

if __name__=="__main__":
    print('roots, changes of phase, products of indicators =',*check_roots(),check_pairs())
    print('OK')
