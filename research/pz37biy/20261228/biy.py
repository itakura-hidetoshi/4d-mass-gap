"""Finite consistency tests for BIY. The code model does not assert Wilson path coverage."""
from fractions import Fraction as Q
from itertools import product
import json
# At the origin and successive shifts, the opposite-arm flip advances the defect by two.
routes=0
for p in range(-20,21):
    for end in range(p, p+21):
        x=p
        for _ in range(end-p+1):
            z=x+1
            assert x==z-1
            x=z+1
        assert x>end
        routes+=1
# Use positive rational weights to check the exact telescoping used for Wilson ratios.
def ratio(xs):
    r=Q(1)
    for x,y in zip(xs,xs[1:]):
        r*=Q(y,x)
    return r
counts=[]
for k in range(6):
    count=0
    for a in product(range(6),repeat=k):
        if 5 in a:
            path=[1]+[x+1 for x in a]+[1]
            assert ratio(path)==ratio(path[::-1])==1
        else:
            count+=1
    assert count==5**k
    counts.append((6**k,count))
print(json.dumps(dict(routes=routes,synthetic_counts=counts)))
