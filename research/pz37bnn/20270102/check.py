"""Rational checks of BNN oscillator, curvature bounds and finite-time obstruction."""
from fractions import Fraction as F
from itertools import product
import json
from math import factorial
cases=0
for k in range(1,101):
    q=F(k,101)
    s=q+1/q-2
    b=(1/q-q)/2
    assert b*b==s+s*s/4
    assert q*q/(2*b)+q==1/(2*b)
    for x,y in product(map(F,range(-3,4)),repeat=2):
        assert (x-y)**2/2+s*(x*x+y*y)/4+b*y*y/2==b*x*x/2+(y-q*x)**2/(2*q)
        cases+=1
for k in range(1001):
    x=F(1000+k,1000)
    r2=4-x*x
    assert r2/32<=1/x**3-F(1,8)<=r2
ratio=(1-F(20,64**2))/16
assert ratio>=F(1,17)
exp16_lower=sum(F(16**j,factorial(j)) for j in range(17))
assert exp16_lower>32*17**2
for m in range(2,1002):
    assert m*(1-(1-F(1,m**2)))==F(1,m)
print(json.dumps(dict(kernel=cases,curvature=1001,diagonal=1000,
    covariance_ratio_lower=str(ratio),correlation_ratio_lower='1/9248',
    wilson_sampling=False),indent=2))
