"""Rational enclosure of trace tests, and a separate numerical SU(2) example."""
import json,math
from fractions import Fraction as F
from scipy import integrate,special,optimize

def traces(L,miss):
    # Independent reset chains. Nontrivial eigenvalues r,1/2,r/2.
    a=F(1,L); r=1-a/(4 if miss else 2)
    j=k=16*L
    def Z(i):return (1+r**i)*(1+F(1,2)**i)
    def H(i):return Z(i)*Z(i+2)-Z(i+1)**2
    # Bounds below include multiplicative integration errors of 1e-22.
    eps=F(1,10**22)
    def bounds(i):
        z=Z(i)
        return z*(1-eps),z*(1+eps)
    def D(i):
        lo,hi=bounds(i);b,c=bounds(i+1);d,e=bounds(i+2)
        return lo*d-c*c,hi*e-b*b
    lo,hi=D(j);assert lo>0
    u=D(j+1)[0]/hi
    # Replace Z_k^(2/k) by concavity upper bound 1+2(Z_k-1)/k in this normalized example.
    lower=u/(1+2*(bounds(k)[1]-1)/k)
    # compute an outward rational bound for the ratio before exponentiation
    c=lower
    A=lambda i: bounds(i+2)[0]-2*c*bounds(i+1)[1]+c*c*bounds(i)[0]
    B=lambda i: bounds(i+2)[1]-2*c*bounds(i+1)[0]+c*c*bounds(i)[1]
    assert A(k+1)>0
    v=min(bounds(k)[1]/bounds(k+1)[0], B(k)/A(k+1))
    prec=10**30
    w=F(math.ceil(v*prec),prec)
    upper=bounds(k)[1]*w**k-1
    assert lower<=r and upper>=r**k
    ok=lower>=1-9*a/16 and upper<=(1-7*a/16)**k
    assert ok!=miss
    return dict(L=L,r=float(r),test_pass=ok,lower=float(lower),upper_display=float(upper)**(1/k))
def loop(L):
    a=F(1,L);n=4*L;lam=1-a/2
    k=optimize.brentq(lambda k: (special.ive(2,k)/special.ive(1,k))**4-float(lam),8*L,20*L)
    def I(i):
        return integrate.quad(lambda v:v**(2*i+2)*math.sqrt(2-v*v/k)*math.exp(-v*v),0,12,epsabs=1e-13,epsrel=1e-13)[0]
    s=I(1)/I(0); s2=I(2)/I(0)
    assert s2-6*s+9<=4 and abs((1-s/k)**4-float(lam))<1e-10
    assert k/L>=12*float(lam)
    m=(1-lam)/(1+lam);r=lam**2
    mesh=m*(1-r)*(r**(-2*n)-1)/(1+r)
    speed=F(52,144)/(lam**2*(1+lam)**2*100)
    response=(1-lam**n)/20
    assert response>=F(3,80) and response**2<F(1,200) and speed<F(1,1000)
    assert mesh<=38 and response**2+speed<F(1,30)
    return dict(L=L,k=k,ka=k/L,mesh=float(mesh),response=float(response),info=float(response**2),
        speed_upper=float(speed),plaquette_rate=0.5,
        rate_under_winding_tuning=-L*math.expm1(4/L*math.log(float(lam))))
print(json.dumps(dict(wilson=[loop(L) for L in [47,64,128,256,512]],
    trace_examples=[traces(L,b) for L in [47,64] for b in [False,True]]),indent=2))
