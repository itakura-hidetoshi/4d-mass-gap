"""Independent finite tests of tilted indexing and transported SU(2) axes."""
from itertools import product, combinations
from math import sqrt
from random import Random
rng=Random(377)
def mul(p,q):
    a,b,c,d=p
    x,y,z,w=q
    return (a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x)
def inv(p):return (p[0],-p[1],-p[2],-p[3])
def unit():
    v=[rng.gauss(0,1) for _ in range(4)]
    s=sqrt(sum(x*x for x in v))
    return tuple(x/s for x in v)
def ad(g,x):return mul(mul(g,x),inv(g))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def tr(g,u,h):return mul(mul(g,u),inv(h))
def test_axes():
    # Lie algebra gradients of H with respect to the two axes
    a,b,g,h,L=[unit() for _ in range(5)]
    a,b=(0,*a[1:]),(0,*b[1:])
    x,y=ad(L,b),ad(inv(L),a)
    assert abs(dot(a,x)-dot(b,y))<1e-12
    assert abs(dot(a,x)-dot(ad(g,a),ad(tr(g,L,h),ad(h,b))))<1e-12
    assert max(abs(c-d) for c,d in zip(ad(g,x),ad(tr(g,L,h),ad(h,b))))<1e-12
    assert max(abs(c-d) for c,d in zip(ad(h,y),ad(inv(tr(g,L,h)),ad(g,a))))<1e-12
def geometry(m):
    mod=(2*m,m,3,3)
    V=list(product(*(range(x) for x in mod)))
    def step(x,i):
        return tuple((a+b)%k for a,b,k in zip(x,[(1,0,0,0),(-1,1,0,0),(0,0,1,0),(0,0,0,1)][i],mod))
    def r(x):
        d,j,z,w=x
        return (-d%(2*m),(j+d)%m,z,w)
    def side(x):return 0 if x[0]%m==0 else 1 if x[0]<m else -1
    swap=(1,0,2,3)
    edges=set()
    faces=set()
    cross=0
    for x in V:
        assert r(r(x))==x and (r(x)==x)==(side(x)==0)
        for i in range(4):
            assert r(step(x,i))==step(r(x),swap[i])
            edges.add((r(x),swap[i]))
        for i,j in combinations(range(4),2):
            y,z=step(x,i),step(x,j)
            w=step(y,j)
            assert w==step(z,i)
            faces.add((r(x),*sorted((swap[i],swap[j]))))
            sides={side(a) for a in (x,y,z,w)}
            if {1,-1}<=sides:
                cross+=1
                assert (i,j)==(0,1) and r(y)==z and r(w)==w and r(x)==x
    assert len(edges)==4*len(V) and len(faces)==6*len(V) and cross==18*m
    return len(edges),len(faces),cross
if __name__=='__main__':
    for _ in range(1000):test_axes()
    print('1000 quaternion tests passed')
    for m in range(2,11):print(m,geometry(m))
