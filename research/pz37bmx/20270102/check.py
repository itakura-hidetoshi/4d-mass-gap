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
    print(f"k={k:g} mean={m:.8f} var={var:.9f} cost/var={fee:.7f} max(kh)={k*max(H):.6f} max|h'|={max(abs(D)):.6f} rms(Z²u)/var^(3/2)={np.sqrt(P@((H*D)**2))/var**1.5:.6f} mixed21={rms21:.5f} mixed12={rms12:.5f} transverse={rms03:.5f}")
