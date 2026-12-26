"""Exhaustive generator test. Every subset is a union of its generators."""
from itertools import combinations,product
from collections import Counter
def check(L):
    n=L//2
    count=Counter()
    for i,j in combinations(range(4),2):
        a,b=sorted(set(range(4))-{i,j})
        def cells(x):
            return {tuple((v-(d==a)*s-(d==b)*t)%L for d,v in enumerate(x))
                    for s,t in product(range(2),repeat=2)}
        for k in range(4):
            # Other coordinates translate independently.
            for h,t in product(range(L),repeat=2):
                x=tuple(t if d==k else 0 for d in range(4))
                flip=lambda p,e:tuple((2*h-y-e)%L if d==k else y for d,y in enumerate(p))
                y=flip(x,int(k in (i,j)))
                plus=lambda c:(c[k]-h)%L<n
                s=cells(x)
                assert len(s)==4 and cells(y)=={flip(c,1) for c in s}
                P=any(map(plus,s))
                N=any(not plus(c) for c in s)
                assert (P and N)==(x==y)
                assert len({x,y})*(int(P)+int(N))==2
                pos={x,y} if P else set()
                dst=set().union(*(cells(p) for p in pos))
                assert all(c in dst and flip(c,1) in dst for c in s if plus(c))
                count[P,N]+=1
    for r in range(1,L):
        k=min(r,n)
        new={i%L for i in range(-k,k)}
        assert len(new)==2*k>r
    return sum(count.values())
print(sum(check(L) for L in range(2,34,2)))
