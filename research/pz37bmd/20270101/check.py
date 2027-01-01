"""Algebra checks. Finite matrices, Gaussian chains and finite atomic quadrature only."""
import numpy as np
from fractions import Fraction as Q
rng=np.random.default_rng(3704)
def R(n,m):return rng.normal(size=(n,m))
def eq(a,b):np.testing.assert_allclose(a,b,atol=2e-9,rtol=2e-9)
def pos(n):
    a=R(n,n)
    return a.T@a+np.eye(n)
for _ in range(240):
    B,D,K=R(3,4),R(3,5),pos(5)
    G=np.linalg.solve(K,D.T)
    A=D@G
    b,w=R(3,1),R(5,1)
    t=np.linalg.solve(np.eye(3)+A,b)
    opt=G@t
    q=lambda u:u.T@K@u
    sq=lambda u:u.T@u
    eq(sq(b-D@w)+q(w),t.T@b+q(w-opt)+sq(D@(w-opt)))
    U=G@np.linalg.solve(A,B)
    eq(D@U,B)
    M=B.T@np.linalg.solve(np.eye(3)+A,B)
    for a in (0,.25,.5,.75,1):
        assert np.linalg.eigvalsh((1-a)**2*B.T@B+a*a*U.T@K@U-M).min()>=-1e-8
    T=R(3,5)
    db=R(3,1)
    d=db-T@opt
    c=np.linalg.solve(K,T.T@t)
    s=np.linalg.solve(np.eye(3)+A,d-D@c)
    z=c+G@s
    eq(sq(s)+q(z),s.T@d+z.T@K@c)
    assert (sq(s)+q(z)<=sq(d)+q(c)+1e-9).all()
print("240 optimality gaps and derivative identities, 1200 trial comparisons passed")
for j in range(1,41):
    rho=Q(j,j+1)
    g=rho*rho
    b=g/(1-g)
    q=b
    for n in range(1,31):
        assert q==g**n/(1-g**n)
        q=b*g*q/(b+g*q)
print("1200 exact Gaussian recurrence checks passed")
for _ in range(200):
    y=R(25,4)
    y/=np.linalg.norm(y,axis=1)[:,None]
    v=R(4,1)
    u=R(4,1)
    x=R(4,1)
    x/=np.linalg.norm(x)
    u-=x*(x.T@u)
    v-=x*(x.T@v)
    dv=-x*(v.T@u)
    beta=1.7
    ell=R(25,1)
    def score(e):
        p=np.exp(ell+beta*y@(x+e*u))
        p/=p.sum()
        a=beta*y@(v+e*dv)
        return (p*a).sum()-a,p
    h,p=score(0)
    dvpart=beta*y@dv
    expected=(p*dvpart).sum()-dvpart-(p*h*(beta*y@u)).sum()
    eq((score(1e-5)[0]-score(-1e-5)[0])/2e-5,expected)
print("200 centered score derivative checks passed")
