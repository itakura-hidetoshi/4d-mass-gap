"""Four separated SU(2) links with identity exterior. Only a conditional test.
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
    for j in range(4):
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
    u,F,x,X,y,Y,z,Z=out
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
    return v,acc,correction,p2
v,z,l,p2=sample(40000)
s=np.mean(p2)/np.mean(l*l)
v,z,l,p2=np.concatenate([np.array(sample(40000)) for _ in range(10)],axis=1)
def report(tag,x):
    print(tag,'mean',x.mean(),'SE',x.std(ddof=1)/np.sqrt(len(x)))
print("fixed exterior SU(2), kappa",k,"training 40000 test",len(z),"s",s)
report("P",p2)
report("E[ZL]+P",z*l+p2)
report("B(s)-B(0)",abs(z+s*l)-abs(z))
report("L2 squared difference",(z+s*l)**2-z**2)
for t in [0,s/2,s]:
    print('t',t,'A',abs(v).mean(),'B',abs(z+t*l).mean(),'q',abs(v).mean()**2/abs(z+t*l).mean())
