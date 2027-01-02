"""Anisotropic temporal Wilson kernel. Exact rational mesh and information.
Numerical Bessel evaluation independently checked by scaled Haar integration."""
from fractions import Fraction as F
from scipy import integrate, special, optimize
import math, json

def run(L):
    a=F(1,L); n=4*L; r=1-a/2; j=4*n
    def recurrence(t):
        v,w=0.,1.
        drift=float(t-r)**2
        err=0.
        for _ in range(j):
            v,w=w,2*w-v-drift*w
            err=max(err,abs((w-v)**2+drift*v*w-1))
        return float(a)*abs(w+v),err
    test,err=recurrence(r)
    test0,err0=recurrence(0)
    assert test>=32>test0 and max(err,err0)<1e-8
    m=(1-r)/(1+r)
    resp=(1-r**n)/20
    path=n*m/400
    info=resp**2
    x=F(1);cost=0
    for _ in range(n):
        y=x/(r*r)
        cost+=m*(y-x)**2
        x=y
    assert cost<=38 and info<=path<=F(9,1600) and info<=F(1,200)
    assert resp>=F(3,80) and r**n>=F(1,64)
    speed=n*F(9, L**3)/(400*a)
    assert speed<=F(1,400) and info+speed<=F(1,30)
    def moment(k):return special.ive(2,k)/special.ive(1,k)
    k=optimize.brentq(lambda k:L*math.log(moment(k))-math.log(float(r)),2*L**2,5*L**2)
    def integral(i):
        return integrate.quad(lambda v: v**(2*i+2)*math.sqrt(2-v*v/k)*math.exp(-v*v),0,12,epsabs=1e-13,epsrel=1e-13)[0]
    z=integral(0); s=integral(1)/z; s2=integral(2)/z
    assert 0<s<1.5 and s2<3.75
    delta=abs((1-s/k)**L-float(r))
    assert delta<1e-10 and abs(3*(1-s/k)-2*s+s2/k)<1e-10
    return dict(L=L,n=n,temporal_coupling=k,haar_residual=delta,mesh_cost=float(cost),
                response=float(resp),endpoint=float(info),path=float(path),
                speed_upper=float(speed),wave_test=test,zero_mode_test=test0,
                recurrence_error=max(err,err0))
print(json.dumps([run(l) for l in [47,64,128,256]],indent=2))
