"""Enumerate only local supports. Count all unordered pairs by exact arithmetic."""
from itertools import combinations
def step(x,d,k=1):
    y=list(x)
    y[d]+=k
    return tuple(y)
def face(x,d,e):
    return {(x,d),(x,e),(step(x,e),d),(step(x,d),e)}
def incident(edge):
    x,d=edge
    for e in range(4):
        if e!=d:
            for z in (x,step(x,e,-1)):
                yield face(z,d,e)
def check(n):
    def varies(edge):
        x,d=edge
        return d<3 and 0<=x[3]<2*n and all(0<=x[j]<=2*n for j in range(3)) and x[d]<2*n
    s=set()
    t=set()
    for i in range(n):
        e=((0,0,0,2*i),1)
        for f in incident(e):s.update(f-{e})
        t.update(face((2,0,0,2*i),1,2))
    assert not s&t
    s=set(filter(varies,s))
    t=set(filter(varies,t))
    volume=3*(2*n)**2*(2*n+1)**2
    overlap=len(s)*len(t)
    p=len(s)*(2*volume-len(s)-1)//2
    q=len(t)*(2*volume-len(t)-1)//2
    if n==2:
        edges=list(s|t)
        assert sum(bool(s.intersection(u)) and bool(t.intersection(u)) for u in combinations(edges,2))==overlap
    print(n,volume,len(s),len(t),p,q,overlap,round(overlap/p,10))
print('N volume S T pairsS pairsT common fraction')
for n in (2,4,8,16,32,64,128):check(n)
