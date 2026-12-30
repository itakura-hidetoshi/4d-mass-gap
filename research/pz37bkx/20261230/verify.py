"""Finite checks of the incidence and velocity identities. No sampling of the Wilson law."""
import itertools as it
from math import tanh, prod, sin, cos
from random import Random
rng=Random(20261230)
def shift(x,a,n=1):
    return tuple(v+n*(b==a) for b,v in enumerate(x))
def face(x,a,b):
    return {(x,a),(x,b),(shift(x,a),b),(shift(x,b),a)}
def star(e):
    x,a=e
    return set.union(*(face(y,a,b) for b in range(4) if b!=a for y in [x,shift(x,b,-1)]))
def row(i):
    x=(0,0,0,2*i)
    f=shift(x,2)
    h=shift(f,0,2)
    u=shift(f,1)
    path=set()
    for a,n in [(0,1),(0,1),(2,1),(1,-1),(2,-1)]:
        v=shift(u,a,n)
        path.add((min(u,v),a))
        u=v
    assert u==h
    return (x,1),(f,1),(h,1),path
rows=[row(i) for i in range(24)]
E={e for *triple,path in rows for e in triple}
for i,(e,f,h,path) in enumerate(rows):
    assert path.isdisjoint(E) and h not in star(e) and f in star(e)
    assert E & (star(e)|star(f)|star(h)|path)=={e,f,h}
    assert all(x[0][3]==2*i for x in E&star(e))
def value(x,k):
    d=[cos(a) for a in x]
    r=[tanh(k*y) for y in d]
    c=[prod(r[:i]+r[i+1:]) for i in range(len(x))]
    v=sum(a*b for a,b in zip(d,c))/len(x)
    assert abs(abs(v)-sum(abs(a*b) for a,b in zip(d,c))/len(x))<1e-12
    z=0
    for i,a in enumerate(x):
        z-=c[i]**2*sin(a)
        for j,b in enumerate(x):
            if i==j:continue
            z-=d[i]*c[j]*k*(1-r[j]**2)*sin(b)*prod(v for l,v in enumerate(r) if l not in (i,j))
    return v,z/len(x),c
err=0
for n,k in it.product((2,3,5,9),(0.5,2,10)):
    for _ in range(50):
        x=[rng.uniform(-3,3) for i in range(n)]
        v,z,c=value(x,k)
        step=1e-6
        def sample(t):return value([a+t*b for a,b in zip(x,c)],k)[0]
        err=max(err,abs((sample(step)-sample(-step))/(2*step)-z))
assert err<1e-7
print('24 rows, 600 scalar checks, maximum acceleration difference',err)
# Inhomogeneous finite chain, exact summation in floating point
from math import exp, sqrt
for trial in range(120):
    n=9
    h=[rng.uniform(-2,2) for _ in range(n)]
    b=[rng.uniform(-0.7,0.7) if (i+trial)%7 else 0.0 for i in range(n-1)]
    xs=list(it.product((-1,1),repeat=n))
    w=[exp(sum(a*y for a,y in zip(h,x))+sum(a*y*z for a,y,z in zip(b,x,x[1:]))) for x in xs]
    z=sum(w)
    av=[sum(a*x[i] for x,a in zip(xs,w))/z for i in range(n)]
    for i,j in it.combinations(range(0,n,2),2):
        cov=sum(a*(x[i]-av[i])*(x[j]-av[j]) for x,a in zip(xs,w))/z
        cap=sqrt((1-av[i]**2)*(1-av[j]**2))*prod(1-exp(-4*abs(v)) for v in b[i:j])
        assert abs(cov)<=cap+1e-12
print('120 inhomogeneous finite chains, 1200 pair bounds passed')
