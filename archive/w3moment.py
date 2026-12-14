from w3 import *
from math import comb, factorial
def upper(k,ds=.003,gs=.17,step=2000,t=3.0,H=1.,sc=1.):
    # G sieve F(eg/sig) H level ds*t
    y0=np.linspace(ds,1,step+1)
    x=(y0[1:]+y0[:-1])/2
    xi=(1-ds)/step
    steps=1
    # discretize x to make FFT
    n=(k//2+1)*step
    v=xi/x
    ha=np.fft.rfft(v,n)
    # weighted Jensen: (B-u)_+^rho
    best=(np.inf,0)
    for m in range(2,k//2):
        v=np.fft.irfft(ha**m,n)[:step]
        xx=m*(ds+xi/2)+np.arange(step)*xi
        r=.999-ds*t-xx
        good=r>0
        xx=xx[good];r=r[good];v=v[good]
        upp=F0(r/gs)*F0(t)/F0(5.3)/factorial(m)
        u0=2*m/k
        if u0>=xx[-1]:continue
        for alpha in np.arange(ceil(u0*100)/100,xx[-1],.005):
            if alpha-u0<1.e-6:continue
            coeff=(alpha-xx).clip(min=0)/(alpha-u0)
            for rho in [1,1.5,2]:
                val=np.sum(v*coeff**rho*upp)/comb(k,m)
                best=min(best,(float(val),m,round(float(alpha),4),rho))
        # formula exact fractional via integrated kernel
    return best
if __name__=="__main__":
 for d in [.002,.0025,.003,.0035,.004]:
    for k in range(13,20):
        print(d,k,upper(k,d,.17,1000),flush=True)
