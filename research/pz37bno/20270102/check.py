"""BNO exact finite checks. No Wilson sampling."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
import json
cases=0
for i,j in product(range(-6,7),repeat=2):
    x,y=F(i,5),F(j,5)
    for z in (F(0),F(2,7),F(-3,2)):
        assert (x-z)**2+(y-z)**2==(x-y)**2/2+2*(z-(x+y)/2)**2
        cases+=1
for m in range(1,61):
    for k in range(51):
        x=F(k,50)
        assert x**m*(1+m*(1-x))<=1
        assert 2*x*(x/m)-m*(x/m)**2==x*x/m
# a = d/dt, a* = t, commutator identity on each monomial.
def fall(n,r):
    return factorial(n)//factorial(n-r) if n>=r else 0
count=0
for n,r,s in product(range(15),range(1,8),range(1,8)):
    lhs=fall(n+s,r)-fall(n,r)
    rhs=sum(comb(r,k)*fall(s,k)*fall(n,r-k) for k in range(1,min(r,s)+1))
    assert lhs==rhs
    count+=1
orders=[comb(4,k)*4**(k-1) for k in (2,3,4)]
assert orders==[24,64,64]
assert 32*16+sum(orders)+2*4*4==696
assert sum(F(5**k,factorial(k)) for k in range(16))*sum(F(1,3**k*factorial(k)) for k in range(10))>192
assert F(15,4)+3*F(16,3)<20
print(json.dumps(dict(midpoint=cases,resolvent=3060,commutators=count,
    mixed_coefficients=orders,upper_constant=696,wilson_sampling=False),indent=2))
