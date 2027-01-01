"""BMG finite analogues and S^3 quadrature. No tuned Wilson measurements."""
import numpy as np
from itertools import product
rng=np.random.default_rng(3707)
def eq(a,b): np.testing.assert_allclose(a,b,rtol=1e-8,atol=3e-10)
# Conditional product on a cycle. Operators on pairs, not commuting across colors.
X=np.array(list(product([-1.,1.],repeat=6)))
I=np.eye(len(X))
def proj(inds,p):
    k=np.delete(X,inds,axis=1)
    W=(k[:,None,:]==k[None,:,:]).all(axis=2)*p[None,:]
    return W/W.sum(axis=1,keepdims=True)
for run in range(80):
    p=np.exp((X*np.roll(X,-1,axis=1))@rng.uniform(-.9,.9,6)+X@rng.normal(0,.3,6))
    p/=p.sum()
    cond=proj([1,2,3,4],p)
    pairs=[[1,3],[2,4]]
    P=[proj(c,p) for c in pairs]
    B=[sum(I-proj([i],p) for i in c) for c in pairs]
    s=rng.normal(size=len(p))
    h=cond@s
    norm=lambda a:p@(a*a)
    old=norm(s)
    A=D=loss=bound=0.
    for step in range(8):
        b=[u@s for u in B]
        a=sum((s*p)@v for v in b)
        d=sum(norm(v) for v in b)
        gains=[norm(s-u@s) for u in P]
        first=np.argmax(gains)
        A+=a; D+=d
        if d>1e-24:
            assert a*a/(2*d)<=gains[first]+1e-10
            bound+=a*a/(2*d)
        for i in [first,1-first]:
            t=P[i]@s
            loss+=norm(s-t)
            s=t
        eq(norm(s)+loss,old)
        eq(cond@s,h)
        assert norm(h)<=norm(s)+1e-10
        assert A*A/(2*D)<=bound+1e-9 and bound<=loss+1e-9
    # implicit update on the full generator
    t=rng.uniform(.01,2)
    G=sum(B)
    r=np.linalg.solve(I+t*G,s)
    eq(norm(s)-norm(r),2*t*((r*p)@(G@r))+t*t*norm(G@r))
    eq(cond@r,h)
print("640 nonlinear sweeps and 80 implicit steps passed")
# Axial S^3 quadrature, nonradial modes available analytically.
x=np.cos(np.arange(1,4097)*np.pi/4097)
p=1-x*x
for k in [0,.1,.5,1,3,6,12,50,200,1000]:
    w=p*np.exp(k*(x-1));w/=w.sum()
    z=w@p/3
    v=w@((x-w@x)**2)
    assert min(z,v)+1e-12>=3/((4+k)*(3+2*k))
    for j in range(1,10):
        y=x**j
        dy=j*x**(j-1)
        ddy=j*(j-1)*x**max(j-2,0)
        A=w@(p*dy**2)
        B=w@((p*ddy+(k*p-3*x)*dy)**2)
        H=w@((p*ddy-x*dy)**2+2*x*x*dy**2)
        eq(B,H+2*A+k*(w@(x*p*dy**2)))
        assert A*A<=(w@((y-w@y)**2))*B+1e-9
print("10 axial covariances and 90 nonlinear spherical tests passed")
# Tiny two-color example for the mistaken repeated-gain rule.
s=np.array([0.,1.])
P=np.diag([1.,0.])
Q=np.full((2,2),.5)
assert np.sum((s-P@s)**2)+np.sum((s-Q@s)**2)==1.5
assert np.sum((Q@P@s)**2)==0
print("noncommuting counterexample passed")
# Gaussian Markov chain: projections onto single time complements.
# Track exactly the last touched slice in each parity sweep.
from fractions import Fraction as Q
for k in (2,4,8,16,32):
    rho=Q(k-1,k)
    n=24
    C=[[rho**abs(i-j) for j in range(n+1)] for i in range(n+1)]
    v=[Q(0)]*(n+1)
    v[0]=rho*rho/(1-rho*rho)
    v[1]=-rho/(1-rho*rho)
    def cov(j):
        return sum(C[j][i]*v[i] for i in range(n+1))
    def energy():
        return sum(v[j]*cov(j) for j in range(n+1))
    for j in range(1,21):
        old=energy()
        gain=Q(0)
        for i in range(1 if j%2 else 2,n,2):
            gain+=v[i]**2*(1-rho*rho)/(1+rho*rho)
            c=v[i]*rho/(1+rho*rho)
            v[i-1]+=c
            v[i+1]+=c
            v[i]=Q(0)
        assert energy()+gain==old
        assert cov(0)==0 and cov(j+1)==-rho**(j+1)
        assert energy()*(1-rho**(2*(j+1)))>=rho**(2*(j+1))
print("100 exact Gaussian locality and loss checks passed")
