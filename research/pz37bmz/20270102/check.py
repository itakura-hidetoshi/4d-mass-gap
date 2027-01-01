"""Independent finite precision checks. No Wilson trajectory data."""
import numpy as np, json
from scipy.integrate import quad
from math import sin,cos,exp,acos,pi
def Q(f,l,r):
    return quad(f,l,r,epsabs=2e-13,epsrel=2e-13)[0]
def w(t,d=0):
    return Q(lambda s:s**2*(s-1)**d*exp((s-1)*t),0,1)
def run(k):
    R=lambda v:sin(v)**2*exp(k*(cos(v)-1))
    norm=Q(R,0,pi)
    E=lambda f:Q(lambda v:R(v)*f(cos(v)),0,pi)/norm
    m=E(lambda u:u)
    def g(x):
        a=acos(x)
        val=Q(lambda v:R(v)*(cos(v)-m),0,a) if x>0 else Q(lambda v:R(v)*(m-cos(v)),a,pi)
        return val/((1-x*x)**1.5*exp(k*(x-1)))
    mom=[E(lambda x:(1+k*(1-x))**j) for j in range(7)]
    row=dict(k=k,mean=m,six=mom[-1],max_ratio=max(mom[j+1]/mom[j]/(2.5+j) for j in range(6)))
    assert row['max_ratio']<1
    if k<=.1:
        X=np.linspace(-.995,.995,101)
        b=np.array([(g(x)-w(k*x))/k**2 for x in X])
        row.update(b_min=min(b),b_max=max(b),speed_ratio=E(lambda x:w(k*x)**2*(2+x*x)/3)/E(lambda x:(1-x*x)/3),ode=max(abs(3*w(k*x)+k*x*(w(k*x,1)+w(k*x))-1) for x in X))
        assert row['speed_ratio']<=2/3 and max(abs(b))<=exp(k)*(1+m)/60
    return row
print(json.dumps([run(k) for k in [.001,.01,.05,.1,1,5,25,100]],indent=2))
