from itertools import product, permutations
from collections import Counter,defaultdict
zero=(0,)*4
def shift(x,d,s=1):
    return tuple(v+s*(j==d) for j,v in enumerate(x))
def faces(e):
    x,d=e
    return {(y,min(d,j),max(d,j)) for j in range(4) if j!=d for y in (x,shift(x,j,-1))}
I=list(product(range(1,4),[0,1]))
def arm(i):
    d,c=i
    x=shift(zero,d,-1) if c else zero
    return [(shift(x,0),d),(shift(zero,d,1-2*c),0),(x,d)]
J={e for i in I for e in arm(i)}
assert len(J)==18
def audit(i,k):
    a,s=i
    b,t=k
    def move(e):
        x,d=e
        y=list(x)
        y[a],y[b]=y[b],y[a]
        j=b if d==a else a if d==b else d
        if s!=t:
            y[1:]=[-v for v in y[1:]]
            if d: y[j]-=1
        return tuple(y),j
    moved={e for e in J if move(e)!=e}
    assert {move(e) for e in J}==J and all(move(move(e))==e for e in J)
    assert not any(s!=t and d and (x,d) not in moved for x,d in J)
    assert move(arm(i)[1])==arm(k)[1]
    mult=Counter(p for e in moved for p in faces(e))
    pairs=[(e,move(e)) for e in sorted(moved) if e<move(e)]
    assert len(moved)==2*len(pairs)
    # BGP reads only this footprint. Test every prefix of its lexicographic copy order.
    copied=set()
    collisions=0
    for e in sorted(J):
        copied.add(e)
        origins=[move(q) if q in copied else q for q in J]
        collisions+=len(set(origins))!=len(origins)
    assert collisions>0 and len(set(origins))==18
    # Track distinct input coordinates as reduced words of a free group.
    labels={e:(j,) for j,e in enumerate(sorted(J),1)}
    state=labels.copy()
    def inv(x): return tuple(-j for j in reversed(x))
    def mul(x,y):
        z=list(x)
        for t in y:
            if z and z[-1]==-t: z.pop()
            else: z.append(t)
        return tuple(z)
    def sign(x,d): return inv(x) if s!=t and d else x
    def micro(e,f):
        d=e[1]
        x,y=state[e],state[f]
        state[e]=mul(x,y)
        state[f]=sign(mul(state[e],inv(y)),d)
        state[e]=sign(mul(inv(sign(state[f],d)),state[e]),d)
    for e,f in pairs: micro(e,f)
    assert all(state[e]==sign(labels[move(e)],e[1]) for e in J)
    for e,f in pairs: micro(e,f)
    assert state==labels
    return len(pairs),len(mult),tuple(sorted(Counter(mult.values()).items()))
out=Counter(audit(i,k) for i,k in permutations(I,2))
assert sum(out.values())==30
for (pairs,n,hist),cases in sorted(out.items()):
    print(dict(cases=cases,pairs=pairs,updates=3*pairs,faces=n,incidence=hist,exponent=2*n))
