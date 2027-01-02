"""Rational finite models. No Wilson measurement."""
from fractions import Fraction as Q
import json
def cheb(z,n):
    while n>1:
        z=2*z*z-1
        n//=2
    return z
cases=0
for m in range(2,66):
    R=Q(2*m,2*m+1)
    n=1
    while n*n<3*m:n*=2
    s=1+Q(1,4*m)
    a=Q(3,5)
    b=Q(4,5)
    for j in range(6):
        x=R*j/5
        f=cheb(2/(R*s)-1,n)
        g=cheb(2*x/(R*s)-1,n)
        assert f>=2 and abs(g)<=1
        u=a*f**3
        v=b*g**3
        w=v*v/(u*u+v*v)
        quotient=1-w+w*x**m
        t=1/(8*a)
        assert quotient>=1-t*t and w<=3*(1-quotient)
        den=1-w+w*x*x
        assert den>=1-w
        cases+=1
# Z uniform, X=Z^2+independent symmetric noise. Nonlinear regression.
z=list(map(Q,range(-2,3)))
mean=sum(t*t for t in z)/5
g=lambda t:t*t-mean
assert sum(t*g(t) for t in z)==0
def err(c):
    return sum((g(t)+i-c*g(t))*(g(t)+j-c*g(t))
               for t in z for i in (-1,1) for j in (-1,1))/20
assert err(1)==0 and err(0)==Q(14,5)
for k in range(1,17):
    lam=Q(1,2**k)
    c=err(0)/(err(0)+lam)
    assert err(c)==(1-c)**2*err(0)
print(json.dumps(dict(boundary_cases=cases,ridge_cases=16,
    best_affine_projection_error_squared=str(err(0)),quadratic_error_squared=str(err(1)),
    wilson_sampling=False),indent=2))
