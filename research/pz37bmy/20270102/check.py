"""Independent numerical checks only. Gauss-Chebyshev (second kind) plus adaptive flux integrals."""
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
N=256
t=np.pi*np.arange(1,N+1)/(N+1)
x=np.cos(t)
for k in (0,0.1,1,5,20,50,100,200):
    P=np.sin(t)**2*np.exp(k*(x-1))
    P/=P.sum()
    m=P@x if k else 0.
    assert abs(m-(ive(2,k)/ive(1,k) if k else 0))<1e-12
    var=P@((x-m)**2)
    def h(u):
        def integrand(v):
            return (m-v)*np.sqrt(1-v*v)*np.exp(k*(v-u))
        a,b=(-1,u) if u<=m else (1,u)
        return quad(integrand,a,b,epsabs=1e-16,epsrel=2e-12)[0]/np.sqrt(1-u*u)
    H=np.array([h(v) for v in x])
    g=H/(1-x*x)
    assert (1-m)/3-1e-8<=min(g) and max(g)<=(1+m)/3+1e-8
    assert abs(P@H-var)<1e-10*var
    assert max(k*H-(1-x))<1e-8
    D=m-x+x*g-k*H
    assert max(abs(D))<=3+1e-8
    fee=P@(g*H)/var
    assert fee<=2/3
    q=1-x*x
    B=g*(x*(D+2*x*g)+g*(q-x*x))
    vy=P@q/3
    rms21=np.sqrt(P@(B**2*q/3))/(var*np.sqrt(vy))
    rms12=np.sqrt(P@((1.5*x*g*q)**2*8/15))/(np.sqrt(var)*vy)
    rms03=np.sqrt(P@(q**3*2/105))/vy**1.5
    T=1+k*(1-x)
    M=[P@T**j for j in range(7)]
    assert all(M[j+1] <= (2.5+j)*M[j]+1e-7 for j in range(6))
    print("sixth moment",round(M[6],6))
    print(f"k={k:g} mean={m:.8f} var={var:.9f} cost/var={fee:.7f} max(kh)={k*max(H):.6f} max|h'|={max(abs(D)):.6f} rms(Z²u)/var^(3/2)={np.sqrt(P@((H*D)**2))/var**1.5:.6f} mixed21={rms21:.5f} mixed12={rms12:.5f} transverse={rms03:.5f}")

# Wilson one plaquette. Fix the two opposite links at identity.
# V(q,s) proportional to exp(k Re(qs)). e(s) = conjugate(s).
from functools import lru_cache
rng=np.random.default_rng(72)
def unit(v):return v/np.linalg.norm(v)
def tangent(q,v):return v-(q@v)*q
def conj(q):return q*np.array([1,-1,-1,-1])
def field(q,H,A,smooth=True):
    k=np.linalg.norm(H)
    if k==0:return tangent(q,A)/3
    e=H/k
    u=q@e
    m=ive(2,k)/ive(1,k)
    a=A@e
    v=A-a*e
    y=q@v
    p=1-u*u
    lo=-1 if u<m else 1
    flux=quad(lambda t:(m-t)*np.sqrt(1-t*t)*np.exp(k*(t-u)),lo,u,epsabs=1e-15)[0]
    g=flux/p**1.5
    Y=(p*v-y*(q-u*e))/2
    theta=np.clip(2-20*k,0,1) if smooth else 0
    return a*g*tangent(q,e)+(1-theta)*Y+theta*(tangent(q,v)-k*u*Y)/3
q,s,A,B,e1,e2=[unit(u) for u in rng.normal(size=(6,4))]
for eps in [1e-3,1e-5,1e-7]:
    for smooth in (False,True):
        diff=np.linalg.norm(field(q,eps*e1,A,smooth)-field(q,eps*e2,A,smooth))
        if smooth:assert diff<eps
        print("axis split",eps,smooth,diff)
for k in [0.01,0.08,1,5,20]:
    H=k*conj(s)
    U=field(q,H,A)
    V=field(s,k*conj(q),B)
    step=1e-5
    basis=np.linalg.svd(q[None,:])[2][1:]
    div=sum(t@(field(unit(q+step*t),H,A)-field(unit(q-step*t),H,A))/(2*step) for t in basis)
    error=abs(-div-H@U-(A@q-ive(2,k)/ive(1,k)*(A@conj(s))))
    cross=A@(field(q,k*conj(unit(s+step*V)),A)-field(q,k*conj(unit(s-step*V)),A))/(2*step)
    print("coupled",k,"score error",error,"cross",cross)
    assert error<1e-7 and abs(cross)>1e-8
for n in [64,128,256,512,1024]:
    X=(1-2/n)**(-2*n)
    delta=(X-1)/n
    C=delta**2*np.ones(n); C[0]=100
    W=2704*np.ones(n); W[0]=1
    print("synthetic",n,"variance",C.sum(),"speed",W.sum(),"split",np.minimum(C,W).sum(),"optimized",(C*W/(C+W)).sum())
