"""Exact finite regressions. No infinite-volume or scaling inference."""
from itertools import product
def run():
    cycles=smaller=total=0
    edges=[(i,j) for i in range(3) for j in range(3) if i!=j]
    for z in product(range(-2,3),repeat=len(edges)):
        m=[[0]*6 for _ in range(6)]
        for (i,j),v in zip(edges,z): m[i][j]+=v
        net=[sum(m[i][j]-m[j][i] for j in range(6)) for i in range(6)]
        raw=sum(abs(m[i][j]-m[j][i]) for i in range(6) for j in range(6))
        cost=sum(map(abs,net))
        assert sum(net)==0 and cost<=raw
        smaller+=cost<raw
        cycles+=cost==0<raw
        total+=1
        # 12 times the cut has divergence 12*net.
        for i in range(6):
            assert sum(2*(net[i]-v) for v in net)==12*net[i]
    ok=0
    for d in product(range(5),repeat=6):
        if all(d[i]+d[i+1]>=4 for i in (0,2,4)):
            assert sum(d)>=12
            ok+=1
    tails=0
    for e in product(range(4),repeat=6):
        for n in range(7):
            assert (n+1)*sum(e[n:])<=sum((l+1)*v for l,v in enumerate(e))
            tails+=1
    print(dict(flows=total,strict=smaller,pure_cycles=cycles,admissible_pairs=ok,tails=tails))
if __name__=='__main__': run()
