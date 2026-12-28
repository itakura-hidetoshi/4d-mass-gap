"""Exact finite checks only. The toy signed paths are not Wilson coefficients."""
from fractions import Fraction as Q
from itertools import product
import json
I=list(product(range(3),range(2)))
G=list(product(range(2),range(3),range(2)))
def rot(g,i):
    r,a,b=g
    return ((a+(-1)**r*i[0])%3,b^i[1])
def gen(i,j):
    return (int(i[0]!=j[0]),0 if i[0]==j[0] else (i[0]+j[0])%3,i[1]^j[1])
def mul(g,h):
    return (g[0]^h[0],*rot(g,h[1:]))
S={gen(i,j) for i in I for j in I}
assert {mul(g,h) for g,h in product(S,repeat=2)}==set(G)
assert len({tuple(rot(g,i) for i in I) for g in G})==12
for i in I:
    assert sum(rot(g,i)==i for g in G)==2
    for j in I:
        assert rot(gen(i,j),i)==j
def p(v):
    return v[0],0
def q(v):
    a=(3*v[0]+4*v[1])/25
    return 3*a,4*a
def sq(v):
    return sum(x*x for x in v)
def dist(v,w):
    return sq([x-y for x,y in zip(v,w)])
assert p(q((Q(1),0)))!=q(p((Q(1),0)))
checks=0
for i,j in product(range(-5,6),repeat=2):
    x=Q(i),Q(j)
    d=max(dist(x,P(x)) for P in (p,q))
    for n in range(1,6):
        for w in product((p,q),repeat=n):
            y=x
            for P in w:
                y=P(y)
            assert dist(x,y)<=n*d
            if 4*sq(y)<=sq(x):
                assert sq(x)<=4*n*d
            checks+=1
counts=[]
for k in range(1,6):
    J=list(product(range(6),repeat=k))
    t=lambda w: int(w[0] not in (0,1))+(1 if w[0]%2 else -1)
    rev=lambda w: (w[0]^1,*w[1:])
    active=[w for w in J if t(w)+t(rev(w))>0]
    assert sum(map(t,J))<=sum(Q(t(w)+t(rev(w)),2) for w in active)
    assert len(active)==4*6**(k-1)
    counts.append((len(J),len(active)))
print(json.dumps(dict(group=len(G),generators=len(S),word_checks=checks,toy_active=counts)))
