from fractions import Fraction as Q
from math import sin,cos,pi,exp,fsum
# Reversible two-state Markov chain, stationary uniform. f(x)=x.
# Conditional mean given both endpoints. All arithmetic exact.
for m in range(1,257):
    a=Q(1,m)
    lam=1-a
    n=2*m
    f=Q(1)
    h=1-lam**n
    k=Q(1,10)
    u=Q(1,2)
    R2=Q(0)
    for l in [-1,1]:
        for r in [-1,1]:
            prob=(1+l*r*lam**(2*n))/4
            R=(l+r)*lam**n/(1+l*r*lam**(2*n))
            R2+=prob*R*R
    assert lam**(2*n)<=R2<=Q(1,16)
    assert h==a*sum(lam**j for j in range(n))
    assert k*h*h<=Q(1,4) and u*(1-R2)>=Q(1,4)
    if m>=160:
        q=m//160
        assert q*a*u*u-2*(q*a*u)**2>=k*q*a/8
print("256 rational bridge and finite probe checks passed")
for t in (0,.125,.25,1,8,64,512,4096):
    N=32768
    data=[]
    for i in range(N):
        x=pi*(i+.5)/N
        z=cos(x)
        a=sin(x)**2
        y=t*a
        data.append((a*exp(t*(z-1)),z,y,y-3*z))
    norm=fsum(s[0] for s in data)
    def E(f):
        return fsum(w*f(z,y,d) for w,z,y,d in data)/norm
    for j in range(4):
        assert abs(E(lambda z,y,d:y**(j+1)-(2*j+3)*z*y**j))<1e-7
    assert abs(E(lambda z,y,d:d*d-1-5*z*z))<1e-8
    assert E(lambda z,y,d:d**4)<=8208
    assert E(lambda z,y,d:abs(d))>=1/91
    print(t,E(lambda z,y,d:abs(d)))
