"""Finite SU(2) Wilson law, Haar importance sampling. Not a continuum tuning."""
import numpy as np, json
from scipy.special import ive
from math import log1p, exp, expm1
rng=np.random.default_rng(370102)
N=16
edges=np.arange(64)
# F2^2 encoded by 0,1,2,3. T is a 3-cycle on nonzero vectors.
def col(x,i):
    a=i
    for j in range(4):
        if x>>j&1:a^=[0,2,3,1][i^j]
    return a
color=np.array([col(x,i) for x in range(N) for i in range(4)])
faces=np.array([[4*x+i,4*(x^(1<<i))+j,4*(x^(1<<j))+i,4*x+j] for x in range(N) for i in range(4) for j in range(i+1,4)])
assert all(len(set(color[f]))==4 for f in faces)
assert np.all(np.bincount(faces.ravel())==6)
def mul(a,b):
    w,x,y,z=np.moveaxis(a,-1,0); v,s,t,u=np.moveaxis(b,-1,0)
    return np.stack((w*v-x*s-y*t-z*u,w*s+x*v+y*u-z*t,w*t+y*v+z*s-x*u,w*u+z*v+x*t-y*s),-1)
conj=np.array([1,-1,-1,-1])
def one():
    q=rng.normal(size=(256,64,4));q/=np.linalg.norm(q,axis=2,keepdims=True)
    a,b,c,d=[q[:,j] for j in faces.T]
    p=[a,b,c*conj,d*conj]
    action=mul(mul(p[0],p[1]),mul(p[2],p[3]))[:,:,0].sum(axis=1)
    grad=np.zeros_like(q)
    for i in range(4):
        v=mul(p[(i+1)%4],mul(p[(i+2)%4],p[(i+3)%4]))
        if i<2:v*=conj
        for j,e in enumerate(faces[:,i]):grad[:,e]+=v[:,j]
    assert np.max(abs((grad*q).sum((1,2))-4*action))<1e-11
    terms=(q*grad).sum(axis=-1)
    assert max(np.max(abs(terms[:,color==c].sum(axis=1)-action)) for c in range(4))<1e-11
    return action,np.linalg.norm(grad,axis=-1)
def ratio(beta,A,H):
    weights=np.exp(beta*A);weights/=weights.sum()
    var=weights@((A-weights@A)**2)
    if beta:
        k=beta*H;m=ive(2,k)/ive(1,k)
        v=1-3*m/k-m*m
    else:v=np.full_like(H,.25)
    local=weights@(H*H*v)
    # conditional mean of the whole action given complement of each color
    M=H*m if beta else np.zeros_like(H)
    between=[]
    for c in range(4):
        Y=M[:,color==c].sum(axis=1)
        between.append(weights@((Y-weights@Y)**2))
    # Use all four total-variance identities as control variates
    vRB=(local.sum()+sum(between))/4
    return np.array([var,local.sum(),local.sum()/var,max(np.bincount(color,weights=local))/var,1/(weights@weights),vRB,local.sum()/vRB])
A,H=map(np.concatenate,zip(*(one() for _ in range(512))))
report={'box':[2]*4,'edges':64,'faces':96,'seed':370102,'samples':len(A),'observable':'sum Re plaquettes','finite':[]}
for beta in [0,1/6912,.1,.2]:
    val=ratio(beta,A,H)
    jk=np.array([ratio(beta,A[i::32],H[i::32])[2] for i in range(32)])
    report['finite'].append(dict(beta=beta,variance=val[0],local_sum=val[1],ratio=val[2],max_color_ratio=val[3],ESS=val[4],conditional_variance_estimate=val[5],conditional_ratio=val[6],block_SE_ratio=jk.std(ddof=1)/np.sqrt(32)))
report['clock']=[]
for n in [128,512,1024,1536,3536,7072,14144]:
    lr=2*log1p(-2/n); X=exp(-n*lr);r=exp(lr)
    sq=expm1(-2*n*lr)*(-expm1(lr))/(1+r)
    grid=np.exp(-np.arange(n+1)*lr)
    assert abs((np.diff(grid)**2).sum()-sq)<1e-9
    report['clock'].append(dict(n=n,X=X,cost19=19*sq,cost4=4*sq))
report["replicate"]=[]
rng=np.random.default_rng(370103)
A,H=map(np.concatenate,zip(*(one() for _ in range(1024))))
for beta in [0,1/6912,.1,.2]:
    v=ratio(beta,A,H)
    vblock=np.array([ratio(beta,A[i::32],H[i::32])[2] for i in range(32)])
    report["replicate"].append(dict(beta=beta,seed=370103,samples=len(A),direct_ratio=v[2],SE=vblock.std(ddof=1)/np.sqrt(32),conditional_ratio=v[6]))
print(json.dumps(report,indent=2))
