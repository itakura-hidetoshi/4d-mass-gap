"""Finite exact checks. These do not assert anything about an infinite Wilson sequence."""
from fractions import Fraction as Q
from itertools import product

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def sq(x):
    return dot(x,x)
def P(x,i):
    z=list(x)
    z[i]=z[i+1]=(x[i]+x[i+1])/2
    return tuple(z)

def weighted_sq(w,x):
    return sum(a*b*b for a,b in zip(w,x))/sum(w)
def proj(w,x,i):
    z=list(x)
    ratio=w[i+1]/w[i]
    z[i]=z[i+1]=(x[i]+ratio*x[i+1])/(1+ratio)
    return tuple(z)
pairs=paths=loops=stops=0
for w in [(1,1,1,1),(1,2,3,4),(8,4,2,1),(1,9,1,9)]:
    w=tuple(map(Q,w))
    M=lambda x:weighted_sq(w,x)
    for h in product(map(Q,range(-2,3)),repeat=4):
        for i in range(3):
            p=proj(w,h,i)
            edge=2*w[i]*w[i+1]/(w[i]+w[i+1])*(h[i]-h[i+1])**2/sum(w)
            assert 2*M(sub(h,p))==edge
            for j in range(3):
                q=proj(w,p,j)
                assert M(q)+edge/2<=M(h)
                pairs+=1
        fixed=(sum(x*y for x,y in zip(w,h))/sum(w),)*4
        z=h
        for _ in range(4):
            z=min((proj(w,z,i) for i in range(3)),key=M)
            assert sum(x*y for x,y in zip(w,z))==sum(x*y for x,y in zip(w,h))
            for i in range(3):
                assert M(sub(z,proj(w,z,i)))<=M(sub(z,fixed))
            stops+=1
    for k in range(6):
        for u in product(range(4),repeat=k+1):
            r=Q(1)
            for a,b in zip(u,u[1:]):
                r*=w[b]/w[a]
            assert r==w[u[-1]]/w[u[0]]
            paths+=1
            if u[0]==u[-1]:
                assert r==1
                loops+=1
print(dict(pairs=pairs,steps=stops,paths=paths,loops=loops))
