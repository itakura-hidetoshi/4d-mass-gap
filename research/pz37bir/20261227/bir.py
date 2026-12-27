"""Finite regression for BIR. Neither a Wilson lattice construction nor a Lean proof."""
from fractions import Fraction as Q
from itertools import product
from math import log,exp,ceil,prod
count=0
for p,q,a,b in product(range(1,10),range(1,10),range(-5,6),range(-5,6)):
    w=Q(p,p+q)
    M=w*a*a+(1-w)*b*b
    I=2*w*(1-w)*(a-b)**2
    assert 0 <= I <= 2*M
    d=0 if not M else -log(1-I/(4*M))
    assert 0<=d and 2*(1-exp(-d))*M<=I+1e-12
    assert (w*a+(1-w)*b)**2<=exp(-d)*M+1e-12
    count+=1
loops=0
for k in range(1,7):
    for path in product((1,2,5,9),repeat=k):
        closed=path+path[:1]
        def ratio(xs):
            return prod(Q(y,x) for x,y in zip(xs,xs[1:]))
        assert ratio(closed)==ratio(closed[::-1])==1
        loops+=1
for theta,k,delta in product((.01,.1,.4),range(9),(-1,0,2,5)):
    N=max(0,ceil((k*log(6)+delta)/theta))
    assert N*theta>=k*log(6)+delta-1e-12
    assert (6**k)*exp(-N*theta)<=exp(-delta)+1e-12
print(count,loops,3*9*4)
