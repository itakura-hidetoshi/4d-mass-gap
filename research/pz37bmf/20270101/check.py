"""Checks for BMF. Finite examples and quadrature, no continuum measurement."""
import numpy as np
from itertools import product
rng=np.random.default_rng(3706)
def eq(a,b): np.testing.assert_allclose(a,b,rtol=3e-9,atol=1e-10)
# S^3 axial density via Chebyshev quadrature of the second kind.
t=np.cos(np.pi*np.arange(1,4097)/4097)
p=1-t*t
for k in [0.,.01,.25,1,2,3,5,10,20,50,100,200,500,1000]:
    w=p*np.exp(k*(t-1)); w=w/w.sum()
    E=lambda v:w@v
    var=E((t-E(t))**2)
    transverse=E(p)/3
    assert min(var,transverse)+1e-13>=3/((4+k)*(3+2*k))
    eq(E(p),E((t-E(t))*(3*t-k*p)))
    for j in range(1,9):
        d=j*t**(j-1)
        dd=j*(j-1)*t**max(j-2,0)
        h=dd*p-t*d
        H=E(h*h+2*(t*d)**2)
        R=E(d*d*p)
        T=E((k*d*p)**2)
        cross=E(h*k*d*p)
        B=E(k*t*d*d*p)
        J=E((p*dd+(-3*t+k*p)*d)**2)
        eq(J,H+2*R+B)
        eq(3*B,T+2*cross)
        eq(3*J,2*H+6*R+H+T+2*cross)
        eq(9*J,9*H+T+6*cross+18*R+2*T)
print('14 one-link covariance checks and 112 radial Bochner checks passed')
def color(n,k):
    return [j%2 if n%2==0 or j!=n-1 else 2 for j in range(n)]
count=0
for dims in product(range(2,8),repeat=3):
    k=2 if all(n%2==0 for n in dims) else 3
    cols=[color(n,k) for n in dims]
    def edge(x,i):return i*k+sum(cols[j][x[j]] for j in range(3) if j!=i)%k
    def nxt(x,i):return tuple((a+(i==j))%dims[j] for j,a in enumerate(x))
    for x in product(*map(range,dims)):
        for i,j in ((0,1),(1,2),(2,0)):
            assert len({edge(x,i),edge(x,j),edge(nxt(x,j),i),edge(nxt(x,i),j)})==4
            count+=1
print(count,'spatial plaquette color checks passed')
for _ in range(200):
    W=rng.uniform(.1,1,size=(3,3,3,3)); W/=W.sum()
    E=lambda f:(W*f).sum()
    def proj(f,j):return np.broadcast_to((W*f).sum(axis=j,keepdims=True)/W.sum(axis=j,keepdims=True),W.shape)
    h=proj(rng.normal(size=W.shape),(1,2))
    c=rng.normal()
    f=rng.normal(size=W.shape)
    s=c*h+f-proj(f,(1,2))
    old=E(s*s)
    gain=0
    for j in [1,2]*5:
        v=proj(s,j)
        gain+=E((s-v)**2)
        s=v
        eq(E(s*h),c*E(h*h))
        eq(E(s*s)+gain,old)
        assert (2*c-E(s*s))*E(h*h)<=1+1e-10
print("2000 noncommuting projection, dual and loss checks passed")
