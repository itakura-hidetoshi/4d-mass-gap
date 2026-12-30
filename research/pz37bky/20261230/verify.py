"""Finite Wilson checks, fixed exterior and sampling configurations. No inference of a tuned limit."""
import numpy as np
from scipy.special import ive
from math import ceil, log
rng=np.random.default_rng(371849)
def unit(z):
    return z/np.linalg.norm(z,axis=-1,keepdims=True)
def mul(a,b):
    p,q=a[...,0:1],b[...,0:1]
    u,v=a[...,1:],b[...,1:]
    return np.concatenate([p*q-(u*v).sum(-1,keepdims=True),p*v+q*u+np.cross(u,v)],axis=-1)
def step(u,d,t):
    r=np.linalg.norm(d,axis=-1,keepdims=True)
    return mul(u,np.concatenate([np.cos(r*t),np.sinc(r*t/np.pi)*t*d],axis=-1))
for N in [2,3,6]:
    W=max(8,ceil(5*log(N+1)))
    n=2*N*W
    grid=np.arange(n).reshape((2*N,W))
    adj=np.zeros((n,n))
    for j in range(2):
        x=np.diff(grid,axis=j)
        p=np.take(grid,range(grid.shape[j]-1),axis=j)
        adj[p,p+x]=1
    adj=adj+adj.T
    assert all(adj[grid[t],grid[t+1]].sum()==W for t in range(2*N-1))
    ext=(6-adj.sum(axis=1))[:,None]*np.eye(4)[0]
    # Identity exterior. Each active spin has six staples, one per incident plaquette.
    coupling=.71
    u=unit(rng.normal(size=(n,4)))
    c=rng.uniform(1,2,(n,n))*rng.choice([-1,1],size=(n,n))
    c=np.triu(c,1);c=c-c.T
    def energy(u):return -coupling*(u*(ext+.5*adj@u)).sum()
    def grad(u):return -coupling*mul(u*np.array([1,-1,-1,-1]),ext+adj@u)[:,1:]
    def field(u):return c@grad(u)
    sel=grid[::2,0]
    opp=grid[::2,1]
    def prediction(u):
        z=(ext+adj@u)[sel]
        r=np.linalg.norm(z,axis=-1)
        return np.mean(ive(2,coupling*r)/ive(1,coupling*r)*(z*u[opp]).sum(-1)/r)
    def speed(u):
        w=field(u)
        return (prediction(step(u,w,1e-6))-prediction(step(u,w,-1e-6)))/2e-6
    v=field(u)
    assert np.min(np.linalg.norm(v,axis=1))>1e-6
    assert abs((grad(u)*v).sum())<1e-9
    err=abs(energy(step(u,v,1e-6))-energy(step(u,v,-1e-6)))/2e-6
    assert err<1e-5
    div=0
    for i in range(n):
        for a in range(3):
            d=np.zeros((n,3));d[i,a]=1
            div+=(field(step(u,d,1e-5))[i,a]-field(step(u,d,-1e-5))[i,a])/2e-5
    assert abs(div)<1e-6
    # Change the common gauge frame.
    g=unit(rng.normal(size=4))
    conjugate=lambda x:mul(mul(g,x),g*np.array([1,-1,-1,-1]))
    assert np.allclose(field(conjugate(u)),conjugate(np.column_stack([np.zeros(n),v]))[:,1:])
    assert abs(speed(u))>1e-6
    print(N,W,n,round(speed(u),6),err,abs(div))
for N in [32,128,512,2048]:
    # Sample a sparse set of intercepted transverse faces. Distinct (m,i) never share a link.
    R=max(1,N//32)
    def links(m,i):
        return {(2*m,2*i,0,0,1),(2*m,2*i,1,0,2),(2*m,2*i,0,1,1),(2*m,2*i,0,0,2)}
    E=set()
    for _ in range(2*N):
        E.add((2*int(rng.integers(1,R+1)),2*int(rng.integers(N)),0,0,1))
    assert sum(bool(links(m,i)&E) for m in range(1,R+1) for i in range(N))==len(E)
print('Finite checks passed')
