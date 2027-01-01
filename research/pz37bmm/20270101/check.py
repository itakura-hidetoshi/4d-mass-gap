from fractions import Fraction as Q
from itertools import product
from math import log
import random
rng=random.Random(37013)
def vec(): return tuple(Q(rng.randrange(-8,9),3) for _ in range(2))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def sq(x): return dot(x,x)
def scale(k,x): return tuple(k*a for a in x)
for i in range(4096):
    v,x,y,w=[vec() for _ in range(4)]
    m=Q(1+i%7,3)
    def D(u): return sub(scale(m,u),scale(-dot(v,u),v))
    r,s=vec()
    j=scale(s,(-x[1],x[0]))
    b=sub(scale(r,x),j)
    assert sq(b)==r*r*sq(x)+sq(j)
    rho=sub(D(w),b)
    loss=2*dot(y,sub(sub(D(x),b),rho))+sq(sub(x,D(y)))
    assert sq(x)-sq(w)==loss-sq(sub(w,D(y)))
    def q(u): return dot(u,D(u))-2*dot(b,u)
    assert q(y)-sq(sub(b,D(y)))/m<=q(w)
    u=scale(1/m,sub(b,scale(dot(v,b)/(m+sq(v)),v)))
    assert D(u)==b and 0<=q(w)-q(u)<=sq(rho)/m
print("4096 exact SPD and skew tests, dual, recentered block and trial passed")
for l,h,t,s,a,b in product(range(1,5),repeat=6):
    assert Q(a*h,l*s)*Q(b*t,l*h)==Q(t,l*l*s)*a*b
print("4096 exact bridge cancellations passed")
for i in range(1,1001):
    beta=Q(i,10)+1
    Z=Q(i,117)
    A=Q(4,3)*beta**2*Z/(4+6*beta)
    J=A/(3+12*beta)
    assert Q(2,7)*J>=Q(4,1575)*Z
print("1000 averaged terminal comparisons passed")
for i in range(1000):
    n=i%19
    U=Q(3)
    L=[Q(rng.randrange(-2,5),100) for _ in range(n)]
    e=[Q(rng.randrange(4),100000) for _ in range(n)]
    Z=U-sum(L)
    P=Q(1,30)+Q(4,1575)*Z-sum(e)
    gain=Q(4,1575)*Z
    for t in reversed(e): gain-=t
    assert P-gain==Q(1,30)
print("1000 exact error budgets including zero steps passed")
print("time checks, a, minimum n, k upper bound")
for a in [Q(1,4),Q(1,10),Q(1,50),Q(1,100),Q(1,1000)]:
    n=1
    while 31*(1-a)**(2*n)>1: n+=1
    assert 31*(1-a)**(2*n)<=1<31*(1-a)**(2*(n-1))
    print(a,n,1/(5*n*a))
print("asymptotic k max (decimal)",2/(5*log(31)))
tetra=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
assert all(sum(z)==0 for z in zip(*tetra))
assert all(sq(sub(x,y))==8 for x in tetra for y in tetra if x!=y)
print("tetrahedral cancellation at equality passed")
for n in range(101):
    L=[Q(rng.randrange(-2,5),100) for _ in range(n)]
    U=[Q(3)]
    for l in L: U.append(U[-1]-l+Q(rng.randrange(5),500))
    assert sum(U[1:])>=n*U[0]-sum((n-i)*l for i,l in enumerate(L))
print("101 joint velocity budgets passed")
