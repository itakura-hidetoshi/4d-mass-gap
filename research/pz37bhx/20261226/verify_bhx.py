"""Finite cross-check for the periodic cut. Exact arithmetic, no Gibbs sampling."""
from itertools import product,combinations
from random import Random
from collections import Counter
from math import prod
D=range(4)
planes=list(combinations(D,2))
rng=Random(37)
def touch(p,L):
    x,I=p
    i,j=sorted(set(D)-set(I))
    return {tuple((y-r*(k==i)-s*(k==j))%L for k,y in enumerate(x)) for r,s in product((0,1),repeat=2)}
def cells(M,L):
    return set().union(*(touch(p,L) for p in M))
def shift(x,y,L):return tuple((a-b)%L for a,b in zip(x,y))
def box(a,w,L):
    return {tuple((x+d)%L for x,d in zip(a,u)) for u in product(*(range(t) for t in w))}
def select_box(M,L):
    """Return (start,widths,axis). None marks a terminal case. M is a set of canonical faces."""
    if L<=0 or L%2: raise ValueError("expected a positive even period")
    if not all(len(x)==4 and all(v in range(L) for v in x) and I in planes for x,I in M):
        raise ValueError("expected canonical faces")
    S=cells(M,L)
    if not S: return (0,)*4,(0,)*4,None
    if len(S)==L**4: return (0,)*4,(L,)*4,None
    widths=sorted(product(range(1,L+1),repeat=4),key=prod,reverse=True)
    w,a=next((w,a) for w in widths if prod(w)<=len(S) for a in sorted(S) if box(a,w,L)<=S)
    k=next(i for i in D if w[i]<L)
    return a,w,k
def test(M,L):
    n=L//2
    a,w,k=select_box(M,L)
    assert k is not None
    m=min(n,w[k])
    B={(shift(x,a,L),I) for x,I in M}
    def cut(p):
        x,I=p
        return (x[k]<n if k in I else x[k]<=n, x[k]>=n or (k not in I and x[k]==0))
    def rev(p):
        x,I=p
        return tuple(((-v-int(k in I))%L if i==k else v) for i,v in enumerate(x)),I
    def copy(j):
        P={p for p in B if cut(p)[j]}
        return P|set(map(rev,P))
    Y,Z=map(copy,range(2))
    assert len(Y)+len(Z)==2*len(M)
    for p in B|Y|Z:
        assert rev(rev(p))==p and cut(rev(p))==cut(p)[::-1]
        assert (p in Y)==((p if cut(p)[0] else rev(p)) in B)
        assert (p in Z)==((p if cut(p)[1] else rev(p)) in B)
    start=tuple((-m*(i==k))%L for i in D)
    new=tuple(2*m if i==k else w[i] for i in D)
    assert box(start,new,L)<=cells(Y,L) and prod(new)>prod(w)
    return w[k]>n
if __name__=="__main__":
  for L in (2,4,6):
    faces=list(product(product(range(L),repeat=4),planes))
    assert select_box(set(),L)==((0,)*4,(0,)*4,None)
    assert select_box(set(faces),L)==((0,)*4,(L,)*4,None)
    dense=set(faces)-{p for p in faces if (0,)*4 in touch(p,L)}
    assert 4*len(dense)>=L**4
    assert prod(select_box(dense,L)[1])==(L-1)*L**3
    assert test(dense,L)==(L>2)
    samples=[{p} for p in faces] if L==2 else []
    samples += [set(rng.sample(faces,rng.randint(1,min(10,(L**4-1)//4)))) for _ in range(45)]
    if L>=4:
        samples.append({((i,0,0,0),(0,1)) for i in range(L-1)})
    print(L,len(samples),sum(test(M,L) for M in samples))
