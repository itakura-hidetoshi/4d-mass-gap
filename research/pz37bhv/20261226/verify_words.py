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
def check(j):
    def swap(u):
        k=U.index(u)
        return U[2*((j-k//2)%3)+k%2]
    trans={}
    for x,u in arms:
        y,v=(swap(x),E) if u==E else (x,swap(u))
        e,s=link(x,u)
        f,t=link(y,v)
        trans[e]=(f,t*s)
    def T(w):
        return tuple((trans[e][0],s*trans[e][1]) if e in trans else (e,s) for e,s in w)
    moved={e for e in support if trans[e]!=(e,1)}
    affected={w for e in moved for w in touching(e)}
    assert len(moved)==12 and len(affected)==56
    C=lambda ws:Counter(map(cyc,ws))
    assert C(center)==C(map(T,center))
    allwords=center+vertical
    oriented=[]
    for x in (O,E):
        two=[word(x,u,v) for u,v in permutations(U,2) if v!=neg(u)]
        one=[word(x,u,E if x==E else neg(E)) for u in U]
        assert all(edges(w[1:3]).isdisjoint(support) for w in two)
        assert all(edges(w[1:]).isdisjoint(support) for w in one)
        allwords+=list(C(two))+one
        ds=[w for w in one if edges(w)&moved]
        layer=two+ds+list(map(inv,ds))
        assert len(layer)==32 and set(C(layer).values())=={2}
        oriented+=layer
    assert C(allwords)==Counter(faces)
    def delta(ws):
        c=C(map(T,ws))
        c.subtract(C(ws))
        return c
    assert delta(list(faces)*2)==delta(vertical*2+oriented)
    return dict(j=j,faces=len(faces),affected=len(affected),ordered=len(oriented))
print(json.dumps([check(j) for j in range(3)]))
