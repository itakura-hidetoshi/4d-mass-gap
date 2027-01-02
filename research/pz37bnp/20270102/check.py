"""Exact combinatorial and rational checks. No numerical Wilson ensemble."""
import json
from itertools import product,combinations
from fractions import Fraction as Q
from collections import defaultdict
def coloring(N):
    def step(x,i):
        v=list(x)
        v[i]=(v[i]+1)%N
        return tuple(v)
    links=defaultdict(set)
    blocks=defaultdict(set)
    pair=[]
    for x in product(range(N),repeat=3):
        for i,j in combinations(range(3),2):
            f=((x,i),(step(x,j),i),(x,j),(step(x,i),j))
            for e in f: links[e].update(f)
            for e in f[:2]: blocks[e].add(len(pair))
            pair.append(f[:2])
    colors={}
    deg=0
    for p,b in enumerate(pair):
        adj=set().union(*(blocks[a] for e in b for a in links[e]))
        assert p in adj and len(adj)<=104
        deg=max(deg,len(adj))
        forbidden={colors[q] for q in adj if q in colors}
        colors[p]=min(set(range(104))-forbidden)
    return dict(N=N,faces=len(pair),max_closed=deg,colors=1+max(colors.values()))
# Real two-state T, F=+/-1. exp(h)=1+u, u/(1+u) <= h <= u.
# The two eigenvalues of the tilted matrix have product r.
cases=0
for m in range(2,102):
    r=Q(2*m,2*m+1)
    S=1/(1-r)
    for k in (12,24,60,120):
        u=Q(1,k*m)
        a=1+u
        trace=(1+r)*(a+1/a)/2
        upper=1+Q(8,3)*S*(u/a)**2
        lower=1+max(0,S/6-Q(2,3))*u**2
        assert upper*upper-trace*upper+r>=0 and 2*upper>=trace
        assert lower*lower-trace*lower+r<=0
        cases+=1
for m in range(1,101):
    for i in range(101):
        x=Q(i,100)*Q(2*m,2*m+1)
        t=m*(1-x)
        assert t>=Q(1,3)
        assert 1/(1+t)<=(1+x)/t<=8/(1+t)
        assert (1+x)/2+(1+x)**2/(2*(1-x))==(1+x)/(1-x)
assert 104*81*2==16848
# Enumerate oriented 4D torus pairs. The two ends of each bond pair
# are linked by one plaquette, and the degree must be six.
def parallel(N):
    edges=defaultdict(int)
    pairs=set()
    for x in product(range(N),repeat=4):
        for j in range(1,4):
            y=list(x)
            y[j]=(y[j]+1)%N
            y=tuple(y)
            pair=frozenset((x,y))
            assert pair not in pairs
            pairs.add(pair)
            edges[x]+=1
            edges[y]+=1
    assert set(edges.values())=={6}
    return len(pairs)
for j in range(1001):
    beta=Q(j,10)
    assert 144*beta**2+24*beta<=(12*beta+1)**2
    assert 3*(5+12*beta)**2<=4*108*(1+beta)**2
    if beta>=1: assert 3*(5+12*beta)**2<=4*217*beta**2
print(json.dumps(dict(parallel_pairs={n:parallel(n) for n in [4,5,6,9]},graph=[coloring(n) for n in [4,5,6,9]],finite_field=cases,
                 multiplier=10100,wilson_sampling=False),indent=2))
