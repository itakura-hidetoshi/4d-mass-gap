"""BNJ: finite checks, not Wilson simulations at positive spatial coupling."""
import json
from fractions import Fraction as Q
from math import exp,log
from scipy.special import ive
import sympy as S
m,i,u,k=S.symbols('m i u k')
assert S.expand((m+i*(1-m))-(m+(i+1)*(1-m))*m-i*(1-m)**2)==0
b=k*(1-17*u/20)/3
assert S.expand(k*u-3*b*u-17*k*u**2/20)==0
assert S.expand((b-k/20)*(19*k/20-b)-(b*(k-b)-19*k**2/400))==0
assert Q(19,400)*Q(141,2)-Q(17,60)>Q(17,20)
assert Q(4,5)*Q(47,187)<Q(1,4)
assert Q(7,8)**16-Q(96,32512)-Q(16,32512)**2>Q(1,9)
rows=[]
for L in (47,64,128,256,512,1024,2048):
    k=12*L
    m=ive(2,k)/ive(1,k)
    assert m**(128*L)<=1/65536
    r=m**4
    # Cross-covariance of the two averages over [0,1) and [3,4).
    cov=r**(2*L+1)*((1-r**L)/(L*(1-r)))**2
    assert abs(cov-sum(r**(3*L+j-i) for i in range(L) for j in range(L))/L**2)<1e-9
    rows.append(dict(L=L,rate=-L*log(r),lag4=r**(4*L),boxes=cov))
limit=4*exp(-1)*(1-exp(-.5))**2
assert abs(rows[-1]['boxes']-limit)<0.0002
print(json.dumps(dict(free_model=rows,limit_lag4=exp(-2),limit_boxes=limit),indent=2))
