from fractions import Fraction as F
from random import Random
from math import factorial
rng=Random(37015)
def avg(vals,w): return sum(a*b for a,b in zip(vals,w))
N=0
for h in (1,2,4,8,16):
    a=F(1,h)
    n=2*h
    delta,theta=F(1,4),F(3,4)
    W=lambda x:(1+x)*(1-a*x/2)**n
    for i in range(161):
        x=F(2*h*i,160)
        assert W(theta)**2*(x-delta)*(theta-x)<=(theta-delta)*W(x)**2*(theta-x)
        if i: assert W(x)<=W(prev)
        prev=x
        N+=1
print(N,"pointwise spectral checks passed")
# Negative mode at -1 is allowed. A positive witness with arbitrarily small
# mass does not give uniform normalization.
for h in [2,4,8,16]:
    a=F(1,h)
    x=[F(1,2),F(2),F(2*h)]
    for j in range(1,41):
        w=[F(1,2**j),F(1,2**(j+6)),1-F(65,2**(j+6))]
        r=1
        mu=[p*(1-a*t/2)**(2*r) for p,t in zip(w,x)]
        b=avg([(t-delta)*(theta-t) for t in x],mu)
        weight=lambda t:(1+t)**2*(1-a*t/2)**(4*h)
        d2=avg([weight(t) for t in x],mu)
        energy=avg([t*weight(t) for t in x],mu)
        assert b>0 and energy<theta*d2
        assert weight(theta)*b<=(theta-delta)*(theta*d2-energy)
print("160 positive witnesses including tiny mass passed")
assert avg([(t-delta)*(theta-t) for t in [F(1,2),F(2)]],[F(1,2)]*2)<0
print("negative witness despite band mass confirmed")
# An exact reversible binary chain. r is its nonconstant eigenvalue.
for k in range(1,100):
    r=F(k,100)
    s=r*r/(1-r*r)
    for n in range(1,30):
        q=r**n
        I=q*q/(1-q*q)
        assert I<=r**(n-1)*s
        assert (1-r)*(1+r)*s==r*r
print("2871 reversible projection bounds passed")
for _ in range(2000):
    m=F(rng.randint(1,100),100)
    S=F(rng.randint(2,300),60)
    I=F(rng.randint(0,100),6000)
    W=(S-I)/m
    t=60*S/m
    assert I+W/t<=F(1,30)
print("2000 bridge budgets passed")
for h in range(2,501):
    a=F(1,h)
    s=(1-a)**2/(2*a-a*a)
    beta=F(2)
    U=(1+2*s)/(2+18*beta)
    F0=1-2*U-16*beta*U+2*(s-beta*U)
    assert F0==0
print("499 signed curvature boundary identities passed")
exp_upper=sum(F(-4,5)**j/factorial(j) for j in range(17))
assert (1-exp_upper)*F(5,8)>F(3441693,10000000)
assert F(4,5)*(31*F(3441693,10000000)**2-1)>F(213762,100000)
print("rational exponential and fee threshold passed")
# A common minorization factor cannot certify a uniformly bounded time
# for a slow mode. These exact products concern the bound, not actual I_n.
for k in range(2,101):
    a=F(1,k)
    n=2*k
    q=1-a
    Smin=(1-a)**2/(2*a-a*a)
    assert q**(n-1)*Smin>=F(k,256)
print("99 lower bounds on uniform-contraction estimates passed")
# Scalar budget consistency only. Not a Wilson realization.
for k in range(5,301):
    a=F(1,k)
    beta=2
    eta=F(1,120)
    U=F(k,30)
    n=5*k
    t=U*n/(3*eta)
    A=F(1,100)
    H=1/U
    S=F((k-1)**2,2*k-1)
    assert A+beta*U/n<=F(1,30)-eta
    assert A+beta*U/n+U*n/(3*t)<=F(1,30)
    assert 1+2*S<=(2+18*beta)*U
    assert H*U==1
print("296 scale and joint budget consistency checks passed")
