"""Exact oriented-link and boundary checks. Run under Python 3.11+."""
from itertools import combinations, product
from math import prod
axes=range(4)
planes=list(combinations(axes,2))
O=(0,)*4
def shift(x,i,n=1): return tuple(v+n*(i==j) for j,v in enumerate(x))
def word(p):
    x,(i,j)=p
    return ((x,i,1),(shift(x,i),j,1),(shift(x,j),i,-1),(x,j,-1))
def rim(L):
    P=list(product(range(L),repeat=4))
    D=set(product(P,axes))
    def wrap(x):return tuple(v%L for v in x)
    def cyclic(p):return tuple((wrap(x),i,s) for x,i,s in word(p))
    periodic=set(product(P,planes))
    inc={(y,(i,j)) for x in P for i,j in planes for y in [x,shift(x,i,-1),shift(x,j,-1)]}
    direct={(x,ij) for x in product(range(-1,L),repeat=4) for ij in planes
            if any((z,k) in D for z,k,_ in word((x,ij)))}
    assert direct==inc
    bulk={p for p in inc if all((x,k) in D for x,k,_ in word(p))}
    assert bulk<=periodic and all(word(p)==cyclic(p) for p in bulk)
    assert len(bulk)==6*(L-1)**2*L**2
    assert len(periodic-bulk)==12*L**3-6*L**2
    assert len(inc-bulk)==24*L**3-6*L**2
    stars=[]
    for x in product(range(0,L-1,2),range(1,L-1,2),range(1,L-1,2),range(1,L-1,2)):
        star={(y,(0,j)) for j in (1,2,3) for y in (x,shift(x,j,-1))}
        assert star<=bulk and len(star)==6
        stars.append(star)
    mask=set().union(*stars)
    assert len(mask)==6*len(stars)
    if L>=4: assert L**4<=256*len(stars)
    assert all(2-int(p in mask)==2-sum(p in d for d in stars) for p in periodic)
    print(L,len(bulk),len(periodic-bulk),len(inc-bulk),len(stars))
for L in (2,4,6,8,10):rim(L)
# ±I in SU(2). One displaced temporal edge is -I, all others +I.
z=shift(O,0,3)
bad=(shift(z,1),0)
def star(x):
    return [word((y,(0,j))) for j in (1,2,3) for y in (x,shift(x,j,-1))]
def dd(x):
    v=[prod(-1 if (a,i)==bad else 1 for a,i,s in w if (a,i)!=(x,0)) for w in star(x)]
    return sum((1-v[2]*v[l])-(1-v[0]*v[l]) for l in [1,3,4,5])
assert all((a,i)!=bad for w in star(O) for a,i,_ in w)
assert dd(O)==0 and dd(z)==-8
print('DD at 0 and 3e0',dd(O),dd(z))
