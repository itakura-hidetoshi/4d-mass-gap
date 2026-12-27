"""Finite regression only. Rational weighted edge projections and reversal pairs."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def norm2(x):
    return sum(a*a*b for a,b in zip(x,mu))

def project(x,i):
    y=list(x)
    y[i]=y[i+1]=(mu[i]*x[i]+mu[i+1]*x[i+1])/(mu[i]+mu[i+1])
    return y

def mass(x):
    return sum(a*b for a,b in zip(x,mu))

steps=0
for mu in ([F(1),F(2),F(4),F(3)],[F(5),F(1),F(1),F(1)]):
    for raw in product(range(-2,3),repeat=4):
        x=[v-mass(raw)/sum(mu) for v in raw]
        for k in range(12):
            if not norm2(x):
                break
            y=min((project(x,i) for i in range(3)),key=norm2)
            assert norm2(y)<norm2(x) and mass(y)==0
            assert norm2(y)+norm2([a-b for a,b in zip(x,y)])==norm2(x)
            steps+=1
            x=y

edges=[(0,1),(1,0),(1,2),(2,1),(0,2),(2,0),(1,1)]
R=[1,0,3,2,5,4,6]
def flux(w):
    f=defaultdict(int)
    for (a,b),c in zip(edges,w):
        f[a]+=c
        f[b]-=c
    return sum(map(abs,f.values()))
sharp=0
for w in product(range(-1,2),repeat=len(edges)):
    v=[F(z+w[R[j]],2) for j,z in enumerate(w)]
    budget=sum(abs(z-w[R[j]]) for j,z in enumerate(w))
    assert flux(v)==0 and flux(w)<=budget
    sharp+=int(0<flux(w)==budget)
assert sharp>0
print(steps,3**len(edges),sharp)
