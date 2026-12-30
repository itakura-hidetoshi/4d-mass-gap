"""Several separated SU(2) links with identity exterior. Only a conditional test.
The selected-link prediction is evaluated as a function of the opposite link."""
import numpy as np
from scipy.special import ive
rng=np.random.default_rng(1782)
k=.25
a=6*k
def dot(x,y):return (x*y).sum(axis=1)
def sample(n):
    # Haar tilted by exp(a Re U), one independent link at a time.
    out=[]
    for j in range(3+16):
        val=[]
        left=n
        while left:
            q=rng.normal(size=(2*left+32,4))
            q/=np.linalg.norm(q,axis=1,keepdims=True)
            accepted=q[rng.random(len(q))<np.exp(a*(q[:,0]-1))][:left]
            left-=len(accepted)
            val.append(accepted)
        q=np.concatenate(val)
        out.extend([q[:,0],q[:,1:]])
    u,F,x,X,y,Y,z,Z=out[:8]
    r=np.sqrt(26+10*u)
    l=ive(2,k*r)/ive(1,k*r)
    lp=1-l*l-3*l/(k*r)
    lpp=-2*l*lp-3*lp/(k*r)+3*l/(k*r)**2
    j=l/r
    jp=k*lp/r-l/r**2
    jpp=k*k*lpp/r-2*k*lp/r**2+2*l/r**3
    mp=5*j+(1+5*u)*jp*5/r
    mpp=50*jp/r+(1+5*u)*(25*jpp/r**2-25*jp/r**3)
    R=x[:,None]*F+np.cross(F,X)
    fx=dot(F,X)
    v=-a*mp*fx
    zlin=-a*a*mp*dot(R,Y)
    acc=a*a*(mpp*fx**2-mp*(u*dot(X,X)+dot(R,Y-F)))
    v1sq=a*a*mp**2*dot(R,R)
    w2sq=a**4*mp**2*(dot(R,R)-dot(R,Y)**2)
    p2=a*a*dot(Z,Z)*v1sq*w2sq
    correction=-3*a*a*v1sq*(z*y+dot(Z,Z))*zlin

    coeff=-3*a*a*v1sq*zlin
    mean=ive(2,a)/ive(1,a)
    limit=coeff*(mean*y+3*mean/a)
    L=np.stack([coeff*(out[j]*y+dot(out[j+1],out[j+1])) for j in range(6,len(out),2)])
    return np.vstack([v,acc,p2,L[0]*L[1],limit,*[L[:m].mean(axis=0) for m in (1,2,4,8,16)]])
def evaluate(n):
    v,z,p,c,h,*ls=np.concatenate([sample(10000) for _ in range(n)],axis=1)
    return v,z,p,c,h,ls+[h]
v,z,p,c,h,ls=evaluate(5)
steps=[p.mean()/np.mean(l*l) for l in ls]
v,z,p,c,h,ls=evaluate(30)
print('kappa',k,'test',len(v),'cross',c.mean(),'limit norm squared',np.mean(h*h),'P',p.mean())
print('baseline',np.mean(abs(z)),np.mean(abs(v))**2/np.mean(abs(z)))
for m,l,s in zip([1,2,4,8,16,'limit'],ls,steps):
    b=abs(z+s*l)
    print(m,'s B q gram residualIBP SE',*(round(x,7) for x in [s,b.mean(),np.mean(abs(v))**2/b.mean(),np.mean(l*l),np.mean(z*l+p),np.std(z*l+p)/np.sqrt(len(v))]))
