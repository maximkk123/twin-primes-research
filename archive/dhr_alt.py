from dhr_linear import *
def test2(a=1.0615,g=.17,l=1,b=.999,debug=False,w=None):
    C=(1+2*l)/3
    if w is None:w=(C-.5)/l
    h=C/l
    T=1-l*(2/b-2)
    if C-l*g>1+1e-10 or h>1.00001:return -100
    v=T*np.interp(a/g,xx,f)
    us=np.linspace(g,w,151)
    u=us[:,None]
    t=np.minimum(us,u)
    X=(u-t)*np.interp((a-u-t)/t,xx,f)/t/t
    x=g*l*np.trapezoid(np.trapezoid(X,us,axis=1)/us,us)
    y=np.trapezoid((2*(C-l*us)-1)*g*np.interp((a-us)/us,xx,F)/us/us + (1.-C+l*us)*np.interp((a-us)/g,xx,F)/us,us)
    u=np.linspace(w,h,401)
    z=np.trapezoid((C-l*u)*np.interp((a-u)/g,xx,F)/u,u)
    if debug:print(a,g,C,l,h,w,v,x,y,z,v+x-y-z)
    return v+x-y-z
if __name__=="__main__":
    for a in [1.01,1.025,1.04,1.06,1.08]:
        for g0 in [.14,.16,.17,.19,.2,.22,.24,.25,.26,.27,.28,.29,.30]:
            print(a,g0,[round(float(test2(a,g0,l)),4) for l in [1.,1.05,1.1,1.15,1.2,1.25,1.3,1.35,1.4,1.45]])
