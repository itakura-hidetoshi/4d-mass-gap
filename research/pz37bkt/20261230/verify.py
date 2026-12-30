"""Finite geometry and integer checks. Independent of the Lean audit."""
from itertools import product
def check(L):
    # Quotient by (L,L),(L,-L) in (time,space). Store sums and differences.
    M=2*L
    V={(a,d) for a,d in product(range(M),repeat=2) if (a-d)%2==0}
    flip=lambda v:(v[0],-v[1]%M)
    step=lambda v,k:((v[0]+1)%M,(v[1]+k)%M)
    side=lambda v:0 if v[1]%L==0 else 1 if v[1]<L else -1
    assert len(V)==2*L**2
    counts=[0,0,0]
    for v in V:
        assert flip(v) in V and flip(flip(v))==v and side(flip(v))==-side(v)
        assert (flip(v)==v)==(side(v)==0)
        a,b=step(v,1),step(v,-1)
        c=step(a,-1)
        assert c==step(b,1)
        assert step(flip(v),1)==flip(b) and step(flip(v),-1)==flip(a)
        assert min(side(v)*side(a),side(v)*side(b))>=0
        if side(a)*side(b)<0:
            assert flip(a)==b and flip(v)==v and flip(c)==c
            counts[0]+=1
        else:
            assert abs(side(v)+side(a)+side(b)+side(c))==sum(abs(side(x)) for x in [v,a,b,c])
            counts[side(v)]+=1
    assert counts==[2*L,L*(L-1),L*(L-1)]
    # Ordinary torus of side 2L has no pointwise fixed second mirror.
    x=(L,0)
    assert x!=x[::-1] and (x[1]-x[0])%M==L
for L in range(3,33):check(L)
for N in range(101):
    for m in range(1,36):
        classes=[list(range(r,N,m)) for r in range(m)]
        assert sorted(i for c in classes for i in c)==list(range(N))
        assert sum(map(len,classes))==N
for x,y in product(range(201),range(101)):
    assert 100*min(100,x)-100*(100-y)<=x*y
print('30 tilted tori, 3535 partitions and 20301 overlap inequalities passed')
