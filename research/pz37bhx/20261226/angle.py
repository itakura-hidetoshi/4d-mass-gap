"""Translated BHW star pairs. Exact finite permutations on the two orientations of each edge.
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

from sympy.combinatorics import Permutation, PermutationGroup
def tr(e,d): return (add(e[0],d),e[1])
def pair(d):
    B={tr(e,d) for e in support}
    D=sorted(support|B)
    idx={e:k for k,e in enumerate(D)}
    def shift(p,b,i):
        return U[2*p[i//2]+(i%2 ^ b)]
    def perm(offset,p,b):
        arr=list(range(2*len(D)))
        for x,u in arms:
            v=shift(p,b,U.index(x if u==E else u))
            e,s=link(x,u)
            f,t=link(v,E) if u==E else link(x,v)
            l=idx[tr(e,offset)]
            r=idx[tr(f,offset)]
            for a in (0,1): arr[2*l+a]=2*r+(a^(s!=t))
        return Permutation(arr)
    groups=[[perm(offset,p,b) for p in permutations(range(3)) for b in (0,1)] for offset in (O,d)]
    assert all(len(set(g))==12 and PermutationGroup(g).order()==12 for g in groups)
    G=PermutationGroup(groups[0]+groups[1])
    N=len({w for e in D for w in touching(e)})
    return len(support&B),N,int(G.order())
offsets={add(x,neg(y)) for x,i in support for y,j in support if i==j}
data=Counter(pair(d) for d in sorted(offsets))
assert pair((5,0,0,0))==(0,144,144)
print(sorted(data.items()))
