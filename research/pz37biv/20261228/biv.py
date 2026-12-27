"""Finite cross-checks only. The formal claims and assumptions are in the Lean leaf."""
from itertools import product
from math import factorial as fac, pi, sin, cos
from fractions import Fraction as Q
import json

def shift(v,i,s):
    return tuple(x+s*(j==i) for j,x in enumerate(v))

org=(0,0,0,0)
six={shift(org,i,s) for i in [1,2,3] for s in [-1,1]}
faces={tuple(sorted((x,shift(x,i,s)))) for x in six for i in [1,2,3] for s in [-1,1]}
counts=[]
for s in [-1,1]:
    on={shift(org,1,s),shift(org,1,-2)}
    counts.append(sum((x in on) != (y in on) for x,y in faces))
assert len(faces)==36 and counts==[5,7]

def monomial(z,w,i,j):
    return z**(i+1)*w.conjugate()**(j+1)*w**j*z.conjugate()**i

def slope(z,w,i,j,q):
    h=0.000001
    def at(t):
        return monomial(z*cos(t)+w*q*sin(t),w*cos(t)-z*q.conjugate()*sin(t),i,j)
    return (at(h)-at(-h))/(2*h)

errors=[]
for i,j,k in product(range(9),range(9),range(21)):
    z=cos(k*pi/40)*(0.6+0.8j)
    w=sin(k*pi/40)*(0.8-0.6j)
    lhs=slope(z,w,i,j,1)-1j*slope(z,w,i,j,1j)
    rhs=2*abs(z)**(2*i)*abs(w)**(2*j)*((i+1)*abs(w)**2-(j+1)*abs(z)**2)
    errors.append(abs(lhs-rhs))
assert max(errors)<1e-8
def M(i,j):
    return Q(fac(i)*fac(j),fac(i+j+1))
for i,j in product(range(40),repeat=2):
    assert (i+1)*M(i,j+1)==(j+1)*M(i+1,j)
    assert M(i+1,j)+M(i,j+1)==M(i,j)
n=0
for a,b,x,y in product(range(1,10),range(1,10),range(-4,5),range(-4,5)):
    p=Q(a*x+b*y,a+b)
    d=Q(a*b,(a+b)**2)
    signed=d*(x*x+y*y)-2*d*x*y
    assert signed==(a*(x-p)**2+b*(y-p)**2)/(a+b)
    n+=1
print(json.dumps(dict(incident=len(faces),counts=counts,rotation_samples=len(errors),
    max_finite_difference_error=max(errors),moment_checks=1600,signed_exact=n)))
