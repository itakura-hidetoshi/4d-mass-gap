from fractions import Fraction as F
from random import Random
from math import exp, sqrt
r=Random(37023)
for _ in range(1000):
    xyz=[r.randint(-9,9) for j in range(3)]
    t=sum(v*v for v in xyz)
    u,y,z,w=[F(v,1+t) for v in [1-t]+[2*v for v in xyz]]
    Y=((z*z+w*w)/2,-y*z/2,-y*w/2)
    assert y*Y[0]+z*Y[1]+w*Y[2]==0
    assert sum(v*v for v in Y)==(z*z+w*w)*(1-u*u)/4<=(z*z+w*w)/4<=F(1,4)
    assert abs(z*Y[1]+w*Y[2])<=F(1,2)
print('1000 rational S3 tangent, speed and derivative checks passed')
# Conditional exact S2 moments at fixed u.
for k in range(101):
    u=F(k,50)-1
    r2=1-u*u
    m=r2/3
    b=r2*r2/6
    assert b<=m/2
    for j in range(1,11):
        # f=y^j. E[Y f]=j E[y^(j-1)(r²-y²)]/2
        def moment(l): return F(0) if l%2 else r2**(l//2)/(l+1)
        assert F(j,2)*(r2*moment(j-1)-moment(j+1))==moment(j+1)
print('1010 exact angular Ward checks passed')
# Tilted S3 Haar quadrature via Chebyshev second kind.
from math import cos,sin,pi
for kappa in (0,.25,1,4,16,64):
    weights=[]
    for i in range(1,513):
        a=i*pi/513
        u=cos(a)
        h=sin(a)**2
        weights.append((h*exp(kappa*(u-1)),h,u))
    Z=sum(q for q,h,u in weights)
    m=sum(q*h/3 for q,h,u in weights)/Z
    b=sum(q*h*h/6 for q,h,u in weights)/Z
    assert 0<b<=m/2+1e-13
    assert abs(kappa*m-sum(q*u for q,h,u in weights)/Z)<1e-12
    print('kappa,m,b',kappa,round(m,9),round(b,9))
for L in (2,4,8,16,32,64):
    n=4*L
    x=(1-F(1,2*L))**(-2)
    R=x**n-1
    m,b,tau=F(1,4),F(5,48),F(9*n)
    assert n*m/tau<=F(19,676)
    alpha=F(1)
    J=P=W=F(0)
    for i in range(n):
        d=(x-1)*x**i
        C=d*d*m
        A=C+2704*b/tau
        t=-C/A
        assert -1<=t<=0
        rho=(1+t)**2*m
        fee=t*t*b/tau
        assert C-C*C/A==d*d*rho+2704*fee<=1352*m/tau
        alpha-=d/R
        J+=C-C*C/A
        P+=(1/d+rho)*(d/R)**2
        W+=fee*alpha**2
    assert alpha==0 and J<=38 and P+W<=F(1,30)
    print('model L, J, total',L,round(float(J),7),round(float(P+W),7))
