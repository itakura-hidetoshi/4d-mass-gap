"""BIQ finite checks. No continuum or Lean certification inferred."""
from fractions import Fraction as F
from itertools import product
from math import exp, log, isclose
cases=0
for i,j,a,b in product(range(1,10),range(1,10),range(-5,6),range(-5,6)):
    p=F(i,i+j)
    q=1-p
    r=q/p
    mean=p*a+q*b
    M=p*a*a+q*b*b
    loss=M-mean**2
    disp=(p*r/(1+r)+q/(1+r))*(a-b)**2
    low=(p*min(1,r)+q*min(1,1/r))*(a-b)**2
    assert low<=2*disp and disp==2*loss and 0<=loss<=M
    if M and mean:
        d=log(M/mean**2)
        assert isclose(2*(1-exp(-d))*float(M),float(disp),abs_tol=1e-12)
    cases+=1
assert log(6)>1
# One closed path, a single projection and a positive margin.
M=F(25,2) # (4,-3)
out=F(1,4)
d=log(M/out)
assert d>log(6)+1 and isclose(exp(-d),out/M)
t=[20,-20,1/50,1/50,-2,1]
assert sum(t)==sum((t[i]+t[i^1])/2 for i in range(6))
assert sum(t)<=exp(-1)
print(cases, "weighted two-state tests; paired cancellation; log gap",d-log(6))
