"""BHP exact combinatorial regression. No numerical approximation of SU(2)."""
from itertools import product, combinations, permutations
from collections import Counter
import json

def geometry(L):
    def move(x,i,d=1,wrap=True):
        a=list(x)
        a[i]+=d
        if wrap:a[i]%=L
        return tuple(a)
    sites=set(product(range(L),repeat=4))
    links={(x,i) for x in sites for i in range(4)}
    tree={(x,i) for x,i in links if i==0 and x[0]+1<L}
    residual=links-tree
    inc=Counter()
    interior=per=outside=0
    parents={}
    side=Counter()
    for i,j in combinations(range(4),2):
        bases=sites|{move(x,h,-1,False) for x in sites for h in (i,j)}
        core={x for x in sites if max(x[i],x[j])+1<L}
        interior+=len(core)
        per+=len(sites-core)
        outside+=len(bases-sites)
        for x in sites:
            edges=[(x,i),(move(x,i),j),(move(x,j),i),(x,j)]
            inc.update(edges)
            if i==0 and x[0]+1<L:
                assert edges[0] in tree and edges[2] in tree
                assert edges[1] in residual and edges[3] in residual
                assert edges[1] not in parents
                parents[edges[1]]=edges[3]
            if L%2==0:
                for k in range(4):
                    def classify(y,h):
                        t=2*y[k]+int(h==k)
                        return 0 if t in (0,L) else (1 if t<L else -1)
                    s={classify(y,h) for y,h in edges}
                    assert not {-1,1}<=s
                    side[sum(s)]+=1
                    assert (s=={0})==(k not in (i,j) and x[k] in (0,L//2))
    assert set(inc)==links and set(inc.values())=={6}
    assert len(residual)==3*L**4+L**3
    assert len(parents)==3*(L**4-L**3)
    assert all(u[0][0]==v[0][0]+1 for u,v in parents.items())
    assert per==12*L**3-6*L**2 and outside==12*L**3
    assert interior+per==6*L**4
    assert side[1]==side[-1]
    for a,n in product(range(L),range(1,L//2+1)):
        arc={(a+i)%L for i in range(n)}
        ref={(2*(a+n)-1-x)%L for x in arc}
        assert not arc&ref and arc|ref=={(a+i)%L for i in range(2*n)}
    return dict(L=L,links=len(links),faces=6*L**4,residual=len(residual),increments=len(parents),
                periodic=per,infinite=per+outside,side_tests=sum(side.values()))

# Noncommutative finite model, counting Haar. Two chains with three steps total.
def check_group():
    G=list(permutations(range(3)))
    def mul(x,y):return tuple(x[i] for i in y)
    def inv(x):return tuple(x.index(i) for i in range(3))
    inc=Counter()
    for a,b,c,d,e in product(G,repeat=5):
        inc[mul(inv(a),b),mul(inv(b),c),mul(inv(d),e)]+=1
    assert len(inc)==6**3 and set(inc.values())=={36}
    return len(inc)

print(json.dumps(dict(geometry=[geometry(L) for L in range(2,10)],S3=check_group()),indent=2))
