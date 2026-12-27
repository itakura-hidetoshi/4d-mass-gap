"""Finite exact checks. These do not assert anything about an infinite Wilson sequence."""
from fractions import Fraction as Q
from itertools import product

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def sq(x):
    return dot(x,x)
def P(x,i):
    z=list(x)
    z[i]=z[i+1]=(x[i]+x[i+1])/2
    return tuple(z)

longest=blocks=0
words=steps=ends=charges=0
for x in product(map(Q,range(-2,3)),repeat=4):
    y=tuple(t-sum(x)/4 for t in x)
    start=y
    for _ in range(5):
        if sq(y)==0:
            break
        before=y
        threshold=sq(y)/64
        chain=[y]
        while True:
            delta,z=max((sq(sub(y,P(y,i))),P(y,i)) for i in range(3))
            if delta<threshold:
                break
            assert sq(y)-sq(z)==delta
            y=z
            chain.append(y)
            steps+=1
        m=len(chain)-1
        blocks+=1
        longest=max(longest,m)
        assert m*threshold<=sq(before)-sq(y)
        assert m<=64
        for t in chain:
            assert dot(y,y)+sq(y)<=dot(y,t)+sq(t)
            charges+=1
        assert 4*sq(y)<=3*sq(before)
    assert 4*sq(y)<=sq(start)
    words+=1
    for i,j in product(range(3),repeat=2):
        q=P(P(x,i),j)
        assert sq(sub(x,q))<=2*(sq(x)-sq(q))
        assert sum(q)==sum(x)
        ends+=1
codes=0
for k in range(6):
    seen=set()
    for word in product(range(6),repeat=k):
        state=0
        for d in word:
            state=6*state+d
        assert state not in seen
        seen.add(state)
        codes+=1
    assert len(seen)==6**k
print(dict(words=words,steps=steps,charges=charges,ends=ends,blocks=blocks,longest=longest,codes=codes))