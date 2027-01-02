"""Deterministic finite tests and rational bounds. No fitted Wilson data."""
import itertools as it
from fractions import Fraction as F
import json
T=(0,2,3,1)
def col(x,i):
    a=i
    for j,v in enumerate(x):
        if v%2:a^=T[i^j]
    return a
def check(L):
    good=bad=0
    for x in it.product(range(L),repeat=4):
        def shift(i):
            return tuple((v+(k==i))%L for k,v in enumerate(x))
        for i,j in it.combinations(range(4),2):
            c=set([col(x,i),col(x,j),col(shift(i),j),col(shift(j),i)])
            if len(c)==4:good+=1
            else:bad+=1
    assert (bad==0)==(L%2==0)
    return dict(L=L,good=good,bad=bad)
beta=F(1,6912)
q=36*beta
# exp(x) <= 1/(1-x), 0<=x<1
bound=(102*beta)**2/((1-228*beta)*(1-q))
assert bound<F(1,64)
budget=F(4*3480,188)/(1+F(63,64)**2)
assert budget<38 and F(252,251)**1024<59
def exact(n):
    a=F(4,n);r=(1-a/2)**2;X=1/r**n
    mesh=(1-r)*(X*X-1)/(1+r)
    assert X<59 and mesh<=budget
    return dict(n=n,X=float(X),sum_delta_sq=float(mesh),lazy_score_budget=float(a*mesh/2))
checks=0
for p in range(17):
    v=F(p,16)
    for n in [4,32,188,1024]:
        a=F(4,n);lam=1-a/2
        full=(1-lam)**2*v+lam**2*(1-v)
        lazy=(1-lam)**2*v
        assert full>=a*a/4 and ((lazy<=a*a/256)==(v<=F(1,64)))
        checks+=1
for C,W in it.product(range(1,19),range(20)):
    t=-F(C,C+W)
    assert (1+t)**2*C+t*t*W==F(C*W,C+W) and 4*t*t*W<=C
print(json.dumps(dict(colors=[check(L) for L in [2,3,4,6,8]],contraction=str(q),ratio_bound=str(bound),ratio_upper=float(bound),mesh_upper=float(budget),clocks=[exact(n) for n in (188,256,1024,4096)],projection_checks=checks,speed_checks=360),indent=2))
