"""Haar importance sampling for a finite Wilson box, identity exterior.
No stochastic result is an axiom or a uniform bound."""
import numpy as np
from scipy.special import ive
from scipy.optimize import minimize_scalar
def mult(a,b):
    p,q=a[...,0:1],b[...,0:1]
    u,v=a[...,1:],b[...,1:]
    return np.concatenate([p*q-(u*v).sum(-1,keepdims=True),p*v+q*u+np.cross(u,v)],axis=-1)
def step(u,d,t):
    r=np.linalg.norm(d,axis=-1,keepdims=True)
    return mult(u,np.concatenate([np.cos(r*t),np.sinc(r*t/np.pi)*t*d],axis=-1))
def run(N,k=.05,B=512):
    rng=np.random.default_rng(6300+N)
    shape=(2*N,N,4)
    n=int(np.prod(shape))
    grid=np.arange(n).reshape(shape)
    adj=np.zeros((n,n))
    for j in range(3):
        p=np.take(grid,range(shape[j]-1),axis=j)
        adj[p,p+np.diff(grid,axis=j)]=1
    adj+=adj.T.copy()
    ext=(6-adj.sum(axis=1))[:,None]*np.eye(4)[0]
    sel=grid[::2,0,0]
    opp=grid[::2,0,1]
    quiet=adj[sel].sum(axis=0)==0
    quiet[sel]=False
    def skew():
        x=np.triu(rng.choice([-1,1],size=(n,n))*rng.uniform(1,2,size=(n,n)),1)
        return (x-x.T)/np.sqrt(n)
    a=skew()
    ks=np.stack([skew()*quiet[:,None]*quiet[None,:] for _ in range(6)])
    u=rng.normal(size=(B,n,4))
    u/=np.linalg.norm(u,axis=-1,keepdims=True)
    logw=k*(u*(ext+.5*adj@u)).sum(axis=(1,2))
    weight=np.exp(logw-logw.max())
    def grad(u):return -k*mult(u*np.array([1,-1,-1,-1]),ext+adj@u)[...,1:]
    def M(u):
        z=ext[sel]+adj[sel]@u
        r=np.linalg.norm(z,axis=-1)
        return np.mean(ive(2,k*r)/ive(1,k*r)*(z*u[:,opp]).sum(-1)/r,axis=1)
    def V(u,a):
        v=a@grad(u)
        h=2e-5
        return (M(step(u,v,h))-M(step(u,v,-h)))/(2*h)
    def deriv(u,b,a):
        h=1e-4
        v=b@grad(u)
        return (V(step(u,v,h),a)-V(step(u,v,-h),a))/(2*h)
    v=V(u,a)
    z=deriv(u,a,a)
    L=np.column_stack([deriv(u,b,a) for b in ks])
    train=np.arange(B//2)
    sw=np.sqrt(weight[train])
    coef=np.linalg.lstsq(L[train]*sw[:,None],-z[train]*sw,rcond=None)[0]
    corrected=a+np.einsum('i,ijk->jk',coef,ks)
    assert np.max(abs(v-V(u,corrected)))<1e-8
    difference=np.max(abs(z+L@coef-deriv(u,corrected,corrected)))
    assert difference<1e-6
    obj=lambda t:np.average(abs(z[train]+t*(L[train]@coef)),weights=weight[train])
    t=minimize_scalar(obj,method='bounded',bounds=(-4,4)).x
    print("N",N,"edges",n,"mixed derivative error",difference,"t",t)
    for label,ii in [('fit',train),('heldout',train+B//2)]:
        w=weight[ii]
        avg=lambda x: np.average(x,weights=w)
        ori=z[ii]
        de=L[ii]@coef
        y=ori+de
        assert label!='fit' or (avg(y*y)<=avg(ori*ori)+1e-14 and abs(avg(y*de))<1e-11)
        print(label,"ESS %.1f"%(w.sum()**2/(w@w)),"RMS ratio %.6f"%np.sqrt(avg(y*y)/avg(ori*ori)),
          "q raw / L2 / L1-line",*[round(avg(abs(v[ii]))**2/avg(abs(x)),8) for x in [ori,y,ori+t*de]])
for n in (2,3,4):run(n)
