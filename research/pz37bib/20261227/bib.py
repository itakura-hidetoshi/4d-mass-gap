"""Small exact regressions for BIB. Independent checks, not proof authority."""
from itertools import combinations, product
from fractions import Fraction as F
planes=list(combinations(range(4),2))
def move(x,j,d=1):
    return tuple(a+(i==j)*d for i,a in enumerate(x))
def edges(p):
    x,i,j=p
    return ((x,i),(move(x,i),j),(move(x,j),i),(x,j))
def verify(n):
    L=2*n
    Q=set(product(range(L),repeat=4))
    D=set(product(Q,range(4)))
    I=set()
    for x,i in D:
        for j in range(4):
            if j!=i:
                a,b=sorted((i,j))
                I.update(((x,a,b),(move(x,j,-1),a,b)))
    P={(x,i,j) for x in Q for i,j in planes}
    S={p for p in I if all(e in D for e in edges(p))}
    assert len(I-S)==24*L**3-6*L**2 and len(P-S)==12*L**3-6*L**2
    assert S<=P
    for p in S:
        assert all(x==tuple(t%L for t in x) for x,_ in edges(p))
    z=set()
    for t,*r in product(range(n),*(range(n-1) for _ in range(3))):
        y=(2*t,*(2*k+1 for k in r))
        for j in range(1,4):
            for a in (0,-1):
                p=(move(y,j,a),0,j)
                assert p in S and p not in z
                z.add(p)
    assert len(z)==6*n*(n-1)**3 and L**4<=256*n*(n-1)**3
    return L,len(I),len(S),len(z)
for n in (2,3,4):print("L,inc,bulk,marked",*verify(n))
def swap(center,x):
    return tuple(2*u-v for u,v in zip(center,x)) if sum(abs(u-v) for u,v in zip(center,x))==1 else x
for j in (1,2,3):
    for s in (-1,1):
        x=(0,0,0,0)
        for n in range(1,65):
            y=move(x,j,s)
            x=swap(y,x)
            assert x==move((0,0,0,0),j,2*s*n)
print("6 escape rays of 64 moves")
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def frames(x):
    a,b,c,d=x
    return x,(-b,a,-d,c),(-c,d,a,-b),(-d,-c,b,a)
count=0
for x in product(range(-2,3),repeat=4):
    for u in ((1,3,-2,4),(7,-5,8,3),(0,1,0,0)):
        assert sum(dot(u,v)**2 for v in frames(x))==dot(x,x)*dot(u,u)
        count+=1
print("quaternion frame identities",count)
for r in (F(1,100),F(1,3),F(1),F(3),F(100)):
    for f,g in product(range(-3,4),repeat=2):
        p=(f+r*g)/(1+r)
        assert (f-p)**2+r*(g-p)**2==r*(f-g)**2/(1+r)
        assert min(1,r)**2*(f-g)**2<=4*(f-p)**2
print("245 exact projection inequalities")
