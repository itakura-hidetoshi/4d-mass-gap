"""Finite independent checks for BID. No simulation of the infinite Gibbs law."""
from itertools import combinations,product
from fractions import Fraction as Q
for L in (2,3,4,6,8):
    points=set(product(range(L),repeat=4))
    def shift(x,i,s):
        return tuple(t+s*(i==j) for j,t in enumerate(x))
    def axis(x,i,j):
        return [(x,i),(shift(x,i,1),j),(shift(x,j,1),i),(x,j)]
    core=set()
    rim=set()
    strip=set()
    for i,j in combinations(range(4),2):
        sites=points|{shift(x,k,-1) for x in points for k in (i,j)}
        for x in sites:
            links=axis(x,i,j)
            assert any(y in points for y,k in links)
            if all(y in points for y,k in links):
                core.add((x,i,j))
                assert [(tuple(t%L for t in y),k) for y,k in links]==links
            else:
                rim.add((x,i,j))
                if x in points:
                    strip.add((x,i,j))
    assert len(core)==6*(L-1)**2*L**2
    assert len(strip)==6*(2*L-1)*L**2 and len(rim)==len(strip)+12*L**3
    assert len(core|strip)==6*L**4 and core.isdisjoint(rim)
    if L%2==0 and L>=4:
        stars=set()
        for x in product(range(0,L,2),*[range(1,L-1,2)]*3):
            for i in (1,2,3):
                for y in (x,shift(x,i,-1)):
                    assert (y,0,i) in core-stars
                    stars.add((y,0,i))
        assert L**4<=256*(len(stars)//6)
    print(L,len(core),len(strip),len(rim))
# A different candidate may detect each configuration.
for num in range(2,11):
    h=list(range(1,num+1))
    e=[Q(a,2) for a in h]
    r=Q(1,4*num)
    y=[[a if j==i else 0 for j,a in enumerate(h)] for i in range(num)]
    assert all(max(row[j]**2 for row in y)>=num*2*r*(h[j]**2-e[j]**2) for j in range(num))
    assert sum(sum(x*x for x in row) for row in y)>=num*r*sum(a*a for a in h)
    assert all(any(row[j]==0 for j in range(num)) for row in y)
print("BID finite checks passed")
