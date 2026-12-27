"""Finite rational checks, independent of the Lean proof. No sampling of a DLR law."""
from itertools import product
from fractions import Fraction as F

def P(i,x):
    z=list(x)
    z[i]=z[i+1]=(x[i]+x[i+1])/2
    return tuple(z)
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def energy(x):
    return dot(x,x)

# Two projected pairs with a common nonconstant fixed direction.
v=(1,1,-1,-1)
words=0
for f in product(map(F,[-1,0,1]),repeat=4):
    for word in product((0,2),repeat=5):
        z=f
        res=[]
        for i in reversed(word):
            y=P(i,z)
            res.append(sub(z,y))
            z=y
        assert sub(f,z)==tuple(map(sum,zip(*res)))
        assert dot(v,z)==dot(v,f)
        assert energy(f)==energy(z)+sum(map(energy,res))
        words+=1

# Repeated, missing, reversed edges and one loop. All six directions present.
edges=[(0,1),(0,1),(1,0),(1,2),(2,0),(2,2),(3,4),(4,5),(5,3)]
count=sharp=improve=0
for w in product((-1,0,1),repeat=len(edges)):
    M=[[0]*6 for _ in range(6)]
    flux=[0]*6
    for (i,j),a in zip(edges,w):
        M[i][j]+=a
        flux[i]+=a
        flux[j]-=a
    A=[[M[i][j]-M[j][i] for j in range(6)] for i in range(6)]
    assert list(map(sum,A))==flux
    sym=[[M[i][j]+M[j][i] for j in range(6)] for i in range(6)]
    assert list(map(sum,sym))==list(map(sum,zip(*sym)))
    cost=sum(sum(map(abs,row)) for row in A)
    total=sum(map(abs,flux))
    assert total<=cost<=2*sum(map(abs,w))
    sharp+=int(0<total==cost)
    improve+=int(cost<2*sum(map(abs,w)))
    count+=1
print(words,count,sharp,improve)
