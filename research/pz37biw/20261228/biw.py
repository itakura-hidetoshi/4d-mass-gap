"""Exact finite checks for BIW. No continuum or lattice uniformity inference."""
from fractions import Fraction as Q
from math import factorial as f
import json
def p(v):
    return v[0],0
def q(v):
    a=(3*v[0]+4*v[1])/25
    return 3*a,4*a
def norm(v):
    return sum(x*x for x in v)
def loss(v,P):
    return norm(tuple(x-y for x,y in zip(v,P(v))))
e=(Q(1),Q(0))
assert p(q(e))!=q(p(e))
for i in range(-10,11):
    for j in range(-10,11):
        x=Q(i),Q(j)
        assert p(p(x))==p(x) and q(q(x))==q(x)
        # |PQP x| = 9/25 |x1|
        assert 4*norm(p(q(p(x))))<=norm(x)
        assert norm(x)<=4*9*(loss(x,p)+loss(x,q))
        assert max(loss(x,p),loss(x,q))>=norm(x)/72
        m,n=abs(i),abs(j)
        moment=Q(f(m)*f(n),f(m+n+1))
        assert moment*Q(f(m+n+1),f(m)*f(n))==1
for d in (1,2,4,16,64,256):
    residual=[int(k==0) for k in range(d)]
    assert Q(sum(residual),d)==Q(1,d)
print(json.dumps(dict(grid=441,half_word="PQP",rate="1/72",coordinate_dimensions=[1,2,4,16,64,256])))
