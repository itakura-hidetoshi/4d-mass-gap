"""BME checks of transport identities. No Wilson continuum estimate."""
import numpy as np
from fractions import Fraction as Q
from itertools import product
rng=np.random.default_rng(3705)
def eq(x,y): np.testing.assert_allclose(x,y,rtol=5e-10,atol=5e-10)
def unit(n):
    t=rng.normal(size=(n,4))
    return t/np.linalg.norm(t,axis=1)[:,None]
def mul(a,b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]
def loop(x):
    a=np.array([1.,0.,0.,0.])
    for b in x:a=mul(a,b)
    return a[0]
for n in range(3,11):
    for _ in range(75):
        x,y,u=unit(n),unit(n),unit(n)
        z=[mul(mul(u[i],x[i]),u[(i+1)%n]*[1,-1,-1,-1]) for i in range(n)]
        eq(loop(z),loop(x))
        assert (loop(x)-loop(y))**2<=2*n*(1-(x*y).sum(axis=1)).sum()+1e-10
print("600 SU(2) gauge and trace comparisons passed")
for _ in range(80):
    p=rng.uniform(.1,1,size=(3,3))
    p=p/p.sum(axis=1)[:,None]
    U=rng.normal(size=(3,3,2,2))
    A=rng.normal(size=(3,2,2))
    F=A.transpose(0,2,1)@A
    init=rng.normal(size=2)
    P=np.array([1.,0.,0.])
    M=P[:,None]*init
    for j in range(1,6):
        prior=P
        v=np.divide(M,P[:,None],out=np.zeros_like(M),where=P[:,None]>0)
        raw=np.einsum('ijab,ib->ija',U,v)
        P=prior@p
        M=np.einsum('ij,ijab,ib->ja',p,U,M)
        u=M/P[:,None]
        old=new=variance=twin=0.
        for y in range(3):
            new+=P[y]*u[y]@F[y]@u[y]
            for x in range(3):
                w=prior[x]*p[x,y]
                a=raw[x,y]
                old+=w*a@F[y]@a
                variance+=w*(a-u[y])@F[y]@(a-u[y])
                for k in range(3):
                    d=a-raw[k,y]
                    twin+=w*prior[k]*p[k,y]/(2*P[y])*d@F[y]@d
        eq(old,new+variance)
        eq(variance,twin)
        sums=np.zeros_like(M)
        for path in product(range(3),repeat=j):
            x=0
            v0=init.copy()
            for y in path:
                v0=p[x,y]*(U[x,y]@v0)
                x=y
            sums[x]+=v0
        eq(sums,M)
print("400 forward transport, path enumeration, variance and twin checks passed")
for k in range(1,41):
    r=Q(k,k+1)
    R=Q(0)
    for n in range(1,31):
        J=r**(2*n)/(1-r*r)
        R+=1/J
        assert 1/R==r**(2*n)/(1-r**(2*n))
    assert r**3!=r
print("1200 exact Gaussian inverse sums and 40 lost-start counterexamples passed")
# Compare conditional projections with centered two-step bridge controls.
for _ in range(100):
    p=rng.uniform(.1,1,size=(3,3))
    p=p/p.sum(axis=1)[:,None]
    r=rng.normal(size=(3,3,3,3))
    prob=np.einsum('a,ab,bc,cd->abcd',p[0],p,p,p)
    def project(axes):
        return (prob*r).sum(axis=axes,keepdims=True)/prob.sum(axis=axes,keepdims=True)
    z=project((0,1))
    d=np.stack([r-project(j) for j in (0,1)],axis=-1)
    eq((prob[...,None]*d).sum(axis=(0,1)),0)
    W=prob.reshape(-1)
    X=d.reshape(-1,2)
    gram=X.T@(W[:,None]*X)
    b=X.T@(W*r.reshape(-1))
    c=np.linalg.pinv(gram)@b
    upper=(prob*(r-d@c)**2).sum()
    eq(upper,(prob*r*r).sum()-b@c)
    assert (prob*z*z).sum()<=upper+1e-10
    assert upper<=(prob*r*r).sum()+1e-10
print("100 bridge-control Gram comparisons passed")
