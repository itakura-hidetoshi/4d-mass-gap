from scipy.special import ive
from scipy.integrate import quad
from scipy.optimize import brentq
from math import exp,sqrt,log
from fractions import Fraction as Q
import json
results=[]
for L in (47,64,128,256,512,1024):
    m=lambda k: ive(2,k)/ive(1,k)
    k=brentq(lambda k:m(k)**4-1+0.5/L,8*L,16*L)
    def axis(j):
        def integrand(v):
            x=1-v*v/k
            p,r=1.,2*x
            for _ in range(j):
                p,r=r,2*x*r-p
            return exp(-v*v)*v*v*sqrt(2-v*v/k)*p/(j+1)
        return quad(integrand,0,12,epsabs=1e-13,epsrel=1e-13)[0]
    a0=axis(0)
    err=max(abs(axis(j)/a0-ive(j+1,k)/ive(1,k)) for j in range(1,17))
    assert err<1e-11
    fixed=m(12*L)**4
    assert 1-9/(16*L)<fixed<1-7/(16*L)
    j=16*L
    tests=[]
    for d in (2,4):
        r=1-Q(1,d*L)
        z=lambda i:(1+r**i)*(1+Q(1,2**i))
        eps=Q(1,10**12)
        lo=lambda i:z(i)*(1-eps)
        hi=lambda i:z(i)*(1+eps)
        low=lambda i:(lo(i)**2-hi(2*i))/2
        high=lambda i:(hi(i)**2-lo(2*i))/2
        assert low(j)>0
        # E_j <= trace(K^j)^2, E_2j/E_j <= (lambda0 lambda1)^j
        lb=low(2*j)/(high(j)*hi(2*j))
        ub=high(j)/(lo(2*j)/hi(j))**2
        assert lb<=r**j<=ub
        assert (1-Q(9,16*L))**j <= lb
        assert (ub <= (1-Q(7,16*L))**j)==(d==2)
        if d==4: assert lb>(1-Q(7,16*L))**j
        tests.append([d,float(lb)**(1/j),float(ub)**(1/j)])
    results.append(dict(L=L,k=k,ka=k/L,axis_error=err,face_energy=-4*L*log(m(k)),fixed12_rate=L*(1-fixed),binary_intervals=tests))
# Rational unit test for the positive shifted action on an open SU(2) face.
# Haar moment of u^(2i) is Catalan(i)/4^i.
from math import comb,factorial
def moment(n):
    if n%2: return Q(0)
    i=n//2
    return Q(comb(2*i,i),4**i*(i+1))
def certificate(beta,N):
    assert beta>=0 and N+2>2*beta
    l=sum(beta**n/factorial(n)*sum(comb(n,j)*moment(j) for j in range(n+1)) for n in range(N+1))
    tail=(2*beta)**(N+1)/factorial(N+1)/(1-2*beta/(N+2))
    return l,l+tail
for beta in (Q(1,2),Q(1),Q(2),Q(4)):
    l,h=certificate(beta,48)
    u,v=certificate(beta,64)
    assert l<=u<=v<=h and h-l<l*Q(1,10**12)
    assert abs(float(l)-2*exp(2*float(beta))*ive(1,float(beta))/float(beta))<float(l)*1e-12
print(json.dumps(results,indent=2))
