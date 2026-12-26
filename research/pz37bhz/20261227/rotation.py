# Exact quaternion test of the alternative 12-element action, standard library only.
from random import Random
from itertools import product, permutations
from fractions import Fraction as F
from math import prod
I=(1,0,0,0)
def mul(p,q):
    a,b,c,d=p
    w,x,y,z=q
    return a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w
def inv(p):return (p[0],-p[1],-p[2],-p[3])
def chord2(p,q):return sum((x-y)**2 for x,y in zip(p,q))
def norm2(p):return sum(x*x for x in p)
def draw(r):
    p=tuple(r.randint(-4,4) for _ in range(4))
    return I if norm2(p)==0 else mul(p,p) if norm2(p)==1 else tuple(F(x,norm2(p)) for x in mul(p,p))
# Two signed rotations at every sample. Compare log weights by rational arithmetic.
r=Random(37)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(qs):return tuple(map(sum,zip(*qs)))
def scale(a,q):return tuple(a*v for v in q)
units=[(0,1,0,0),(0,0,1,0),(0,0,0,1)]
tests=0
for t in range(1,15):
    c,s=F(t*t-1,t*t+1),F(2*t,t*t+1)
    beta=F(1,1-c)
    for _ in range(12):
        x=draw(r)
        a=add([draw(r) for i in range(4)])
        p=add([draw(r) for i in range(6)])
        d=-dot(draw(r),a)
        f=lambda x:dot(a,x)+d
        w=lambda x:beta*dot(p,x)
        for e in units:
            sign=1 if dot(p,mul(e,x))>=0 else -1
            q=add([scale(c,I),scale(sign*s,e)])
            y=mul(q,x)
            z=mul(q,y)
            assert norm2(y)==norm2(z)==1
            assert f(x)-2*c*f(y)+f(z)==2*(1-c)*d
            assert (1-c)**2*d*d<=3*(f(x)**2+f(y)**2+f(z)**2)
            assert w(x)-w(y)<=6 and w(x)-w(z)<=24
            tests+=1
print(tests,"exact signed rotation tests")
# R1 counterexample to the uncorrected decoder
a,b,v=units[0],I,units[1]
def phi(a,b,x):return mul(mul(a,inv(x)),inv(b))
assert phi(a,b,phi(b,a,v))!=v
assert phi(a,b,phi(inv(b),inv(a),v))==v
