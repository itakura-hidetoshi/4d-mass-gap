"""Finite arithmetic regression only. No assumptions about a tuned sequence."""
from fractions import Fraction as Q
from itertools import product

def norm2(x):
    return sum(t*t for t in x)
def average(x,y):
    return tuple((a+b)/2 for a,b in zip(x,y))
def word(x):
    a,b,c=x
    b=c=(b+c)/2
    a=b=(a+b)/2
    return a,b,c
plans=midpoints=tails=0
for r,s in product([Q(i,j) for i in range(1,10) for j in range(1,10)],repeat=2):
    a,b,c,e=1+min(r,s),max(s-r,0),max(r-s,0),min(r,s)+r*s
    assert min(a,b,c,e)>=0
    assert (a+b,c+e,a+c,b+e)==(1+s,r*(1+s),1+r,s*(1+r))
    assert b+c+e==max(r,s)+r*s
    plans+=1
for x in product(map(Q,range(-4,5)),repeat=3):
    z=tuple(t-sum(x)/3 for t in x)
    for n in range(6):
        y=word(z)
        assert 4*norm2(tuple(a-b for a,b in zip(z,y)))>=norm2(z)
        assert 16*norm2(average(z,y))<=15*norm2(z)
        z=average(z,y)
        midpoints+=1
for c in product(range(-2,3),repeat=5):
    mass=norm2(c)
    M=sum(i*(i+2)*v*v for i,v in enumerate(c))
    for N in range(6):
        assert (N+1)**2*norm2(c[N:])<=M+mass
        tails+=1
print(plans,midpoints,tails)
