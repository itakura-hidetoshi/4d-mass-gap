from fractions import Fraction as Q
from itertools import product
count=0
for q,i,a in product([1,2,4,8,16,32],range(101),[Q(1,64),Q(1,8),Q(1,4),Q(1,2)]):
    z=Q(i,100)
    y=q*(1-z)
    x=z**q
    assert 1-y<=x and x*(1+y)<=1
    assert y-2*y*y-a<=int(a<=y<=Q(1,2))
    assert x-x*x>=(y-2*y*y-a)*a/4
    for p in (4*q,4*q+1,5*q,8*q):
        d=(x+z**(p-q)-x*x-z**(p-2*q))/(1+z**p)
        assert d==x*(1-x)*(1-z**(p-3*q))/(1+z**p)
        if a<=y<=Q(1,2):
            assert d>=a*a/16
        count+=1
print("exact window and periodic tests", count)
for q in (4,16,64,256):
    y=Q(1,4)
    a=Q(1,16)
    x=(1-y/q)**q
    print(q, "moment bound", (y-2*y*y-a)*a/4, "difference", round(float(x-x*x),8))
