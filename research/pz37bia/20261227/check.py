"""BIA independent finite checks, no floating point. Run with Python 3."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(8497)
O=(0,)*4
def add(x,j,s=1):
    return tuple(v+s*(i==j) for i,v in enumerate(x))
def per(x,L):
    return all(0<=i<L for i in x)
def boundary(L):
    D=set(product(range(L),repeat=4))
    total=0
    for i in range(4):
        for j in range(i+1,4):
            I=D|{add(x,i,-1) for x in D}|{add(x,j,-1) for x in D}
            B={x for x in D if x[i]<L-1 and x[j]<L-1}
            assert len(D-B)==(2*L-1)*L**2 and len(I-B)==(4*L-1)*L**2
            total+=len(I-B)
    assert total==24*L**3-6*L**2
for L in range(1,8): boundary(L)
def star(x):
    return [(add(x,j,s),j) for j in range(1,4) for s in (0,-1)]
N=[add(O,j,s) for j in range(1,4) for s in (1,-1)]
P=set().union(*(star(x) for x in N))
R=set(star(O))
assert len(P)==36 and R<=P and len(P-R)==30
assert all(sum(y in N for y in (x,add(x,j)))==1 for x,j in P)
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e
def inv(x):
    a,b,c,d=x
    return a,-b,-c,-d
def unit(k):
    v=[rng.randint(-3,3) for _ in range(3)]
    r=sum(a*a for a in v)
    return tuple(F(a,k*k+r) for a in [k*k-r]+[2*k*t for t in v])
def E(U,p):
    x,j=p
    return 1-mul(mul(U[x,0],U[add(x,0),j]),inv(mul(U[x,j],U[add(x,j),0])))[0]
def dd(v,i,j):
    return sum(mul(inv(v[i]),v[l])[0]-mul(inv(v[j]),v[l])[0] for l in range(6) if l not in (i,j))
def trial(k):
    links=set()
    for x,j in P:
        links.update([(x,0),(add(x,0),j),(x,j),(add(x,j),0)])
    U={e:unit(k) for e in sorted(links)}
    labels=[(U[add(x,0),j],U[x,j]) if x==O else (inv(U[add(x,0),j]),inv(U[x,j])) for x,j in star(O)]
    def chart(U):
        return [mul(mul(a,inv(U[y,0])),inv(b)) for y,(a,b) in zip(N,labels)]
    v=chart(U)
    assert [E(U,p) for p in star(O)]==[1-mul(U[O,0],t)[0] for t in v]
    X=max(E(U,p) for p in P)
    for i in range(6):
        for j in range(i):
            perm=[2*(l//2 if i//2==j//2 else (i//2+j//2-l//2)%3)+((i+j+l)%2) for l in range(6)]
            V=U.copy()
            for y,(a,b),l in zip(N,labels,perm):
                V[y,0]=mul(mul(inv(b),inv(v[l])),a)
            w=chart(V)
            assert w==[v[l] for l in perm] and dd(w,i,j)==-dd(v,i,j)
            assert abs(dd(v,i,j))<=16*X
            assert sum(E(V,p)-E(U,p) for p in R)==0
            assert all(E(V,p)<=9*X for p in P-R)
            assert abs(sum(E(V,p)-E(U,p) for p in P))<=270*X
for k in (1,8,64,1024):
    for _ in range(5): trial(k)
print("7 box sizes, 20 configurations, 300 exchanges, 9000 external faces passed")
