"""Exact support check and an analytic witness in the diagonal SU(2) circle."""
from itertools import product
from fractions import Fraction as Q
def step(x,j,d=1):
    return tuple(y+(d if i==j else 0) for i,y in enumerate(x))
def face(x,j,k):
    return {(x,j),(x,k),(step(x,j),k),(step(x,k),j)}
def star(e):
    x,j=e
    return set().union(*(face(y,j,k) for k in range(4) if k!=j for y in [x,step(x,k,-1)]))
def check(n):
    zero=(0,0,0,0)
    f=(step(zero,2),1)
    h=((9,9,9,0),1)
    z=((12,12,12,0),1)
    g=[(step(zero,r,4),1) for r in range(3)]
    fixed=[f,h,z]+g
    for e in fixed:
        assert not (star(e)&(set(fixed)-{e}))
        assert 0<=e[0][e[1]]<2*n and max(e[0])<=2*n
    support=set().union(*(star(((0,0,0,2*i),1)) for i in range(n)))
    probes=[set().union(*(face(step((0,0,0,2*i),r,4),1,2) for i in range(n))) for r in range(3)]
    assert f in support
    assert not support.intersection([h,z]+g)
    assert not (support|star(f)|star(h)).intersection([z]+g)
    assert not any(star(e)&set(g+[z]) for e in support)
    for r,s in product(range(3),repeat=2):
        assert (set([h,z,g[r]])&probes[s])==({g[r]} if r==s else set())
    # divide p by nonzero a^2 m'(u)/(N^2 sigma^2), with h=0, g=z=pi/2
    def det(a,b,c):
        return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    mat=[]
    for e in g:
        triple=[e,h,z]
        dh=[Q(int(l!=h)) for l in triple]
        dv=[Q(int(l==h)) for l in triple]
        mat.append([det(dh,[-Q(int(l in probe)) for l in triple],dv) for probe in probes])
    assert all(abs(mat[i][j])==int(i==j) for i,j in product(range(3),repeat=2))
    print(n,len(support),[len(x) for x in probes],'diagonal incidence OK, separate spectator OK')
for n in [7,8,16,32,128]:check(n)
