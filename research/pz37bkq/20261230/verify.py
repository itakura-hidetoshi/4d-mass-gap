"""Finite checks of incidence and noncommutative identities, independent of Lean."""
from itertools import product
from fractions import Fraction as F
def add(z,i,n=1):return tuple(c+n*(j==i) for j,c in enumerate(z))
def faces(e):
    z,i=e
    for j in range(4):
        if i==j:continue
        for p in (z,add(z,j,-1)):
            yield frozenset(((p,i),(p,j),(add(p,j),i),(add(p,i),j)))
def path(e):
    z,_=e; w=add(z,1)
    return [(z,0),(add(z,0),0),(add(z,0,2),1),(add(w,0),0),(w,0)]
def check(n,w):
    D={((0,0,j,k),1) for j in range(w) for k in range(2*n)}
    seen=set()
    for e in D:assert not D.intersection(path(e))
    for i in range(n):
        z=(0,0,0,2*i);y=(z,1);h=(z,2);x=(add(z,0,2),1)
        assert [e for e in D if x in path(e)]==[y]
        assert not any(h in path(e) for e in D)
        fy,fh,fx=[set(faces(e)) for e in (y,h,x)]
        assert len(fy&fh)==1 and len([f for f in fh if f&D])==1
        assert not (fx&(fy|fh)) and not any(f&D for f in fx)
        assert not seen.intersection(fy|fh|fx)
        seen.update(fy|fh|fx)
def mul(p,q):
    a,b,c,d=p;w,x,y,z=q
    return a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w
def inv(p):return (p[0],)+tuple(-x for x in p[1:])
def refl(b,y):return mul(mul(b,inv(y)),b)
def gauge(u,y,v):return mul(mul(u,y),inv(v))
if __name__=='__main__':
    for n,w in product(range(1,10),range(2,11)):check(n,w)
    group=[tuple(F(i==j) for j in range(4)) for i in range(4)]
    group+=list(product([F(1,2),F(-1,2)],repeat=4))
    for b,y in product(group,repeat=2):
        t=sum(i*j for i,j in zip(b,y))
        assert refl(b,y)==tuple(2*t*i-j for i,j in zip(b,y))
        assert refl(b,refl(b,y))==y
        for u,v in zip(group,reversed(group)):
            assert gauge(u,refl(b,y),v)==refl(gauge(u,b,v),gauge(u,y,v))
    print("81 strips, 400 quaternion pairs, 8000 gauge checks passed")
