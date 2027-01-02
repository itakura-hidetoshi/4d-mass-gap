"""Exact finite-dimensional checks of BNL formulas. No Wilson sampling."""
from fractions import Fraction as Q
from itertools import combinations
import json

def mul(x,y):
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*y)) for row in x)
def tr(x):
    return sum(x[i][i] for i in range(len(x)))
def diag(x):
    return tuple(tuple(a if i==j else Q(0) for j in range(len(x))) for i,a in enumerate(x))
A=((0,1,0),(1,0,0),(0,0,0))
counts={2:0,4:0}
for n in (4,8,12):
    for r in (Q(1,3),Q(3,4),Q(99,100)):
        T=diag((1,r,r/2))
        powers=[diag((1,r**k,(r/2)**k)) for k in range(n+1)]
        Z=tr(powers[n])
        c2=r*Z/(1+r**n)
        for k in counts:
            for cuts in combinations(range(1,n),k-1):
                d=[b-a for a,b in zip((0,)+cuts,cuts+(n,))]
                mat=powers[0]
                for j in d:
                    mat=mul(mul(mat,A),powers[j-1])
                actual=c2**(k//2)*tr(mat)/Z
                expected=Z**(k//2-1)*(r**sum(d[::2])+r**sum(d[1::2]))/(1+r**n)**(k//2)
                assert actual==expected
                counts[k]+=1
        z=r**(n//4)
        assert z+z**3-2*z**2==z*(1-z)**2
for n in range(1,1001):
    assert 32*n**3*(52+10*n)<=4096*n**5
    assert 1-Q(1,8*n)>Q(2*n,2*n+1)
    assert Q(1,4)*0**n==0
assert Q(7,8)*Q(1,9)**2/2==Q(7,1296)
print(json.dumps(dict(exact_trace_checks=counts,endpoint_cases=1000,
                      separated_lower_bound="7/1296",wilson_sampling=False),indent=2))
