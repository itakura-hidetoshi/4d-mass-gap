"""Exhaustive formal-link comparison modulo cyclic rotation and reversal.
No numerical SU(2) sampling. The independent incidence generator uses only edges."""
from collections import Counter
from itertools import permutations
import json
O=(0,)*4
def unit(j): return tuple(int(k==j) for k in range(4))
def neg(x): return tuple(-t for t in x)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
E=unit(0)
U=[v for i in range(1,4) for v in (unit(i),neg(unit(i)))]
def link(x,v):
    i=next(i for i,t in enumerate(v) if t)
    return ((x if v[i]>0 else add(x,v),i),v[i])
def word(x,u,v):
    return (link(x,u),link(add(x,u),v),link(add(add(x,u),v),neg(u)),link(add(x,v),neg(v)))
def inv(w): return tuple((e,-s) for e,s in reversed(w))
def cyc(w): return min(a[i:]+a[:i] for a in (w,inv(w)) for i in range(len(w)))
def edges(w): return {e for e,_ in w}
def touching(e):
    x,i=e
    for j in range(4):
        if i!=j:
            for y in (x,add(x,neg(unit(j)))):
                yield cyc(word(y,unit(min(i,j)),unit(max(i,j))))
arms=[(x,u) for x in (O,E) for u in U]+[(u,E) for u in U]
support={link(*a)[0] for a in arms}
faces={w for e in support for w in touching(e)}
assert len(support)==18 and len(faces)==72
center=[word(O,u,E) for u in U]
vertical=[word(u,E,v) for u in U for v in U if v!=neg(u)]
assert all(edges(w[1:]).isdisjoint(support) for w in vertical)
def code(x,u,v):
    i,j=map(lambda v:next(k for k,t in enumerate(v) if t),(u,v))
    a,b=sorted([i,j])
    base=add(add(x, u if u[i]<0 else O), v if v[j]<0 else O)
    r=(2 if v[j]<0 else 0) if i<j else (1 if v[j]<0 else 3)
    mirror=(j<i)^(u[i]<0)^(v[j]<0)
    face=word(base,unit(a),unit(b))
    signed=tuple((face[(r+d*t)%4][0],d*face[(r+d*t)%4][1]) for d in [-1 if mirror else 1] for t in range(4))
    assert signed==word(x,u,v)
    return signed
from itertools import product
V=[code(u,E,v) for u in U for v in U if v!=neg(u)]
X=set(faces)-set(map(cyc,center))
assert len(set(map(cyc,V)))==30 and set(map(cyc,V))<=X
hs=[]
for c in (0,1):
    for i,j in product(range(7),repeat=2):
        if i//2==j//2:continue
        axis=U+[E if c else neg(E)]
        w=code(E if c else O,axis[j],axis[i])
        assert all(e not in support for e,_ in w[1:3])
        assert (w[0][0] in support)==(j!=6)
        assert (w[3][0] in support)==(i!=6)
        hs.append((i<j,cyc(w)))
assert Counter(hs)==Counter(product((False,True),X-set(map(cyc,V))))
print('30 vertical and 72 oriented horizontal words verified')

