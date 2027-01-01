"""Finite matrix tests only. Not measurements of a Wilson sequence."""
import numpy as np
rng=np.random.default_rng(20270101)
def rand(n,m): return rng.normal(size=(n,m))
def pos(n):
    A=rand(n,n)
    return np.eye(n)+A.T@A
def eq(x,y): np.testing.assert_allclose(x,y,rtol=1e-9,atol=1e-9)
def solve(C,B,D):
    X=np.linalg.solve(D,C.T)
    return X@np.linalg.solve(C@X,B)
for _ in range(250):
    n=5
    terms=[]
    D=.2*np.eye(4)
    alt=D.copy()
    for j in range(n):
        C=rand(2,4)
        B=rand(2,4)
        F=pos(4)
        L=solve(C,B,D)
        eq(C@L,B)
        U=L+(np.eye(4)-np.linalg.pinv(C)@C)@rand(4,4)
        eq(C@U,B)
        eq(U.T@D@U-L.T@D@L,(U-L).T@D@(U-L))
        terms.append((F,L))
        D=F+L.T@D@L
        alt=F+U.T@alt@U
        assert np.linalg.eigvalsh(alt-D).min()>-1e-7
    v=rand(4,1)
    cost=v.T@D@v
    s=0
    for F,L in reversed(terms):
        s+=v.T@F@v
        v=L@v
    eq(cost,s+.2*v.T@v)
print('250 backward recursions, 1250 weighted orthogonality checks passed')
for _ in range(300):
    y=rand(11,4)
    y/=np.linalg.norm(y,axis=1)[:,None]
    x=rand(11,4)
    x/=np.linalg.norm(x,axis=1)[:,None]
    v=rand(11,4)
    v-=x*(v*x).sum(axis=1)[:,None]
    g=v-y*(v*y).sum(axis=1)[:,None]
    eq((g*g).sum(),(v*v).sum()-((v*y).sum(axis=1)**2).sum())
print('300 product sphere tangent identities passed')
from fractions import Fraction as R
for j in range(1,501):
    a=R(1,j+2)
    M=R(j+1,j+2)
    r=R(1,20)
    k=R(1,160)
    n=-(-(30*(M+r))//a)
    assert 5*k*(30*(M+r)+a)<=1
    assert (M+r)/(n*a)<=R(1,30) and 5*k*n*a<=1
print('500 exact rational joint budget checks passed')
