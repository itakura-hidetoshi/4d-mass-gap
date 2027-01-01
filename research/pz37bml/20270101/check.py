"""BML rational checks. No measurements on a tuned sequence."""
from fractions import Fraction as Q
from itertools import product

def mul(x,y):
    a,b,c,d=x
    r,s,t,u=y
    return (a*r-b*s-c*t-d*u,a*s+b*r+c*u-d*t,a*t-b*u+c*r+d*s,a*u+b*t-c*s+d*r)
def inv(x):
    a,b,c,d=x
    return (a,-b,-c,-d)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
one=(1,0,0,0)
units=[tuple(s*int(i==j) for j in range(4)) for i in range(4) for s in (-1,1)]
hits=0
for a,b,c,d in product(units,repeat=4):
    u=mul(inv(c),a)
    v=mul(d,inv(b))
    exact=all(mul(mul(a,x),b)==mul(mul(c,x),d) for x in units)
    assert exact==(u==v and abs(u[0])==1)
    hits+=exact
print('parallel map checks, identities',len(units)**4,hits)
pts=units+[tuple(Q(x,2) for x in v) for v in product([-1,1],repeat=4)]
for x,y in product(pts,repeat=2):
    M=lambda v,i,j: int(i==j)-v[i]*v[j]
    v=sum(M(x,i,j)*M(y,j,i) for i,j in product(range(4),repeat=2))
    assert v==2+dot(x,y)**2>=2
    for a in units[2:]:
        assert dot(mul(a,x),mul(a,y))==dot(x,y)
print('projection pairs',len(pts)**2)
for beta in [Q(1),Q(3,2),Q(10),Q(1000)]:
    for r in (1,2,3):
        g=Q(2,7)*4*beta**2/(r*(4+6*beta)*(3+12*beta))
        assert g>=Q(4,1575)
        if r<=2:
            assert g>=Q(2,525)
        if beta==1:
            print('r, minimum',r,g)

def mv(A,x):
    return tuple(dot(row,x) for row in A)
def solve(A,x):
    (a,b),(c,d)=A
    det=a*d-b*c
    assert b==c and a>0 and det>0
    return ((d*x[0]-b*x[1])/det,(a*x[1]-c*x[0])/det)
def energy(D,b,w):
    return dot(w,mv(D,w))-2*dot(b,w)
vecs=list(product(map(Q,range(-2,3)),repeat=2))
n=0
for k in map(Q,range(-2,3)):
    D=((Q(4),k),(k,Q(3)))
    for b in vecs:
        u=solve(D,b)
        for w in vecs:
            excess=energy(D,b,w)+dot(u,b)
            h=sub(w,u)
            r=sub(mv(D,w),b)
            assert 0<=excess==dot(h,mv(D,h))<=dot(r,r)
            n+=1
print('matrix minimization checks',n)
# Scalar policy can miss a skew part of mixed coupling.
z=(Q(1),Q(0))
b=(Q(1),Q(1))
D=((Q(2),Q(0)),(Q(0),Q(2)))
assert energy(D,b,solve(D,b))==-1
assert energy(D,b,(Q(1,2),Q(0)))==Q(-1,2)
# Tetrahedron saturates distance threshold.
v=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
assert all(dot(x,x)==3 for x in v)
assert all(dot(sub(x,y),sub(x,y))==8 for x in v for y in v if x!=y)
assert all(sum(x[i] for x in v)==0 for i in range(3))
print('tetrahedron equality verified')
