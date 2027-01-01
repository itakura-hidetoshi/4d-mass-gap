"""Exact arithmetic for BMK. No continuum extrapolation."""
from fractions import Fraction as Q
from itertools import product
count=0
for c,h,p,k,q,fee in product(map(Q,[-2,-1,0,1,2]),repeat=6):
    d=c-p+q+fee
    if d<=0:
        continue
    w=c/d
    for a in (Q(0),Q(1),Q(-2,3),w):
        raw=c+h-2*c*a+a*a*(c-p-k)+a*a*(k+q+fee)
        assert raw==h+c-c*c/d+d*(a-w)**2
        assert raw>=h+c-c*c/d
        count+=1
    assert (c-c*c/d>=-1)==(c*c<=(c+1)*d)
print('signed recurrence',count)
for m,t in product((2,3),[Q(1,20),Q(1),Q(15)]):
    a=2*m*t/(1+2*m*t)
    assert 2*a-a*a*(1+1/(2*m*t))==a
for b in [Q(1,100),Q(1),Q(10),Q(100)]:
    k=6*b
    L=3/((4+k)*(3+2*k))
    assert L>0
    assert 2*L*3/(6*(4+k))==L/(4+k)
    print('beta, guaranteed coefficient (m=3,t=1)',float(b),float(Q(6,7)*b*b*L/(3*(4+k))))
N=0
for x,y,z in product(range(-8,9),repeat=3):
    # positive three-point spectral measure
    v=[Q(x*x,25),Q(y*y,25),Q(z*z,25)]
    m=[sum(w**i for w in v) for i in range(4)]
    if m[2]+m[3]<=m[0]+m[1]:
        assert m[2]<=m[0]
        N+=1
print('passing moment cases',N)
# SU(2) product of quaternion units: right/left factors are isometric
def mul(x,y):
    a,b,c,d=x
    r,s,t,u=y
    return (a*r-b*s-c*t-d*u,a*s+b*r+c*u-d*t,a*t-b*u+c*r+d*s,a*u+b*t-c*s+d*r)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
pts=[tuple(map(Q,v)) for v in product([-1,1],repeat=4)]
pts=[tuple(x/2 for x in v) for v in pts]
for x,y in product(pts,repeat=2):
    a=(0,1,-2,3)
    z=mul(a,x)
    assert dot(z,mul(a,y))==dot(a,a)*dot(x,y)
    assert dot(z,y)+dot(x,mul(a,y))==0
print('quaternion pairs',len(pts)**2)

for b,t,m,r in product([Q(1),Q(2),Q(10),Q(100),Q(10000)],[Q(1),Q(10)],(2,3),(1,2)):
    rate=2*t/(1+2*m*t)*4*b*b/(r*(4+6*b)*(3+12*b))
    assert rate>=Q(2,525)
    if m==2 and r==1:
        assert rate>=Q(4,375)
# trace of the product of two rank-three orthogonal projections
for x,y in product(pts,repeat=2):
    entry=lambda v,i,j: int(i==j)-v[i]*v[j]
    tr=sum(entry(x,i,j)*entry(y,j,i) for i,j in product(range(4),repeat=2))
    assert tr==2+dot(x,y)**2>=2
print('uniform gain and rank-three projection checks passed')
