"""BIT finite checks. Abstract exchange models only, independent of Lean CI."""
from fractions import Fraction as Q
from itertools import product
from math import log,ceil,exp
# Two configurations on each sheet. Within-sheet values coincide.
# Paired flip, ratios (1,b,1,1/b), f=(0,0,1,1).
def gap(m):
    b=Q(1)+Q(1,2**m)
    a=Q(1)
    u=(b-a)/(b+a*b)
    v=(1/a-1/b)/(1/a+1/(a*b))
    # d_0=0 on the two aligned pairs, 1 on mixed pairs.
    # One step x'=u+(1-u)y, y'=v+(1-v)x. Both increase.
    assert 0<u<1 and 0<v<1
    q=(1-u)*(1-v)
    n=ceil(log(.5)/log(float(q)))
    assert n>0 and float(q)**n<=.5 and float(q)**(n-1)>.5
    x=y=Q(0)
    for _ in range(12):
        x,y=u+(1-u)*y,v+(1-v)*x
    assert x==y==1-q**6
    return (m,float(x),2*n)
print('m, value at 12 updates, first even step at 1/2')
for m in (1,4,8,12,16,20):
    print(gap(m))
cases=0
for a,b,x,y in product(range(1,10),range(1,10),range(-5,6),range(-5,6)):
    p=Q(a,a+b)
    r=Q(b,a)
    z=p*x+(1-p)*y
    loss=p*x*x+(1-p)*y*y-z*z
    drift=p*x*r/(1+r)*(x-y)+(1-p)*y/(1+r)*(y-x)
    assert drift==loss==p*(x-z)**2+(1-p)*(y-z)**2>=0
    cases+=1
print('drift cases',cases)
