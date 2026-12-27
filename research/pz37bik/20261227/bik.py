"""Exact finite checks only. No Wilson or continuum inputs."""
from itertools import product
from fractions import Fraction as Q

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def norm2(x):
    return dot(x,x)

def proj(x,i):
    y=list(x)
    y[i]=y[i+1]=(x[i]+x[i+1])/2
    return tuple(y)

def word(x,w):
    for i in reversed(w):
        x=proj(x,i)
    return x

words=pairs=traps=0
for x in product(map(Q,range(-2,3)),repeat=3):
    q=(sum(x)/3,)*3
    assert 4*norm2(sub(x,word(x,[0,1,0])))>=norm2(sub(x,q))
    # A family acting on the first two coordinates only leaves this vector fixed.
    hidden=(Q(1),Q(1),Q(-2))
    assert proj(hidden,0)==hidden and dot(q,hidden)==0
    assert 4*norm2(sub(hidden,word(hidden,[0]*4)))<norm2(hidden)
    traps+=1
    for n in range(6):
        for w in product(range(2),repeat=n):
            z=word(x,w)
            assert norm2(z)<=norm2(x)
            assert sum(z)==sum(x)
            assert max(z)-min(z)<=max(x)-min(x)
            words+=1
    scores=[]
    for i,j in product(range(2),repeat=2):
        y=proj(x,i)
        z=proj(y,j)
        loss=norm2(sub(x,y))+norm2(sub(y,z))
        assert loss==norm2(x)-norm2(z)
        assert dot(z,(1,1,1))==sum(x)
        scores.append(loss)
    assert max(scores)>=dot(scores,[Q(i,10) for i in (1,2,3,4)])
    pairs+=1
flows=0
for w in product(range(-2,3),repeat=6):
    f=[0]*3
    for (i,j),v in zip(((i,j) for i in range(3) for j in range(3) if i!=j),w):
        f[i]+=v
        f[j]-=v
    assert sum(map(abs,f))==2*sum(max(z,0) for z in f)
    flows+=1
print(words,pairs,traps,flows)
