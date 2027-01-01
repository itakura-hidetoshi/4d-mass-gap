"""BMI independent rational checks. No fitted Wilson data."""
from fractions import Fraction as Q
from itertools import product
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def mv(A,x):
    return (A[0]*x[0]+A[1]*x[1],A[1]*x[0]+A[2]*x[1])
def q(A,x):
    return dot(x,mv(A,x))
def solve(A,x):
    a,b,c=A
    d=a*c-b*b
    assert d>0 and a>0
    return ((c*x[0]-b*x[1])/d,(a*x[1]-b*x[0])/d)
def split(S,C,z):
    u=solve(add(S,C),mv(S,z))
    return q(S,sub(z,u))+q(C,u),u
mats=[tuple(map(Q,x)) for x in [(1,0,9),(9,0,1),(3,1,4),(6,-2,2),(5,4,5)]]
vectors=list(product(map(Q,range(-2,3)),repeat=2))
strict=cases=0
for S,C,z in product(mats,mats,vectors):
    val,u=split(S,C,z)
    if any(z):
        s,c=q(S,z),q(C,z)
        assert val<=s*c/(s+c)
        strict+=val<s*c/(s+c)
    for h in vectors:
        y=add(u,h)
        assert q(S,sub(z,y))+q(C,y)==val+q(add(S,C),h)
        cases+=1
print('matrix checks, strict gains',cases,strict)
assert split(mats[0],mats[1],(1,1))[0]==Q(9,5)

for m in (4,8,16,32,64):
    a=Q(1,m)
    n=2*m
    r=1-a
    t=100/a
    S=r*r/(1-r*r)
    p=S
    controls=[Q(0)]
    for j in range(1,n):
        c=r*r*(p+1/t)
        controls.append(S/(S+c))
        p=S*c/(S+c)
    z=Q(1)
    energy=price=Q(0)
    for u in reversed(controls):
        energy+=S*z*z*(1-u)**2
        z=r*u*z
        price+=z*z/t
    assert z==0 and energy+price==p and p<=Q(1,30)
    # scalar Gaussian computation by the tridiagonal normal equation
    D=1+r*r+(1-r*r)/t
    xs=[Q(0),Q(1)]
    for _ in range(n-1):
        xs.append(D*xs[-1]/r-xs[-2])
    assert p==r*(r-xs[-2]/xs[-1])/(1-r*r)
    print('Gaussian m, energy, price',m,float(energy),float(price))

cnt=0
for m,j,n in product(range(2,33),range(-24,25),range(1,33)):
    a=Q(1,m)
    y=1-Q(31,30)*a
    l=Q(j,24)
    x=max(l,0)
    w=1-l**(2*n)
    assert w*l**(2*n)>=y**(2*n)*w+2*n*y**(2*n-1)*((1-y)*w-(1-x))
    cnt+=1
print('weighted pointwise checks',cnt)
# Revealing the next sign before selecting a coefficient breaks centering.
assert sum(max(z,0)*z for z in (-1,1))==1
# Quadratic and fourth moments for a two-valued random multiplier.
assert (0**2+2**2+0**2+0**2)==4 and 2**4==16

assert 5*Q(1,128)*Q(97,4)==Q(485,512)<1
assert 1/(1-Q(97,1024))<Q(10,9)
assert Q(10,9)*(Q(1,48)+Q(1,256))<Q(1,30)
print('conditional uniform budget',Q(10,9)*(Q(1,48)+Q(1,256)))
