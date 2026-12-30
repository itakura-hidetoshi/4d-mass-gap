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
    y=((15,15,15,0),1)
    w=((18,18,18,0),1)
    fixed=[f,h,z,y,w]+g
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
    fresh={h,y,w}
    assert fresh.isdisjoint(support)
    assert all(fresh.isdisjoint(probe) for probe in probes)
    assert all((star(e)&{y,w})==set() for e in g+[h,z,f])
    # At theta_h=0, cos(u)=cos(theta_y)=-1/5, theta_w=pi/2.
    # divide common nonzero factors from V_h, Z_y and H_w.
    # H_y and Z_h have zero cofactor in this determinant.
    v=[1,0,0]
    r=det([0,0,1],[0,Q(-1,5),0],v)
    assert r==Q(1,5)
    assert all(not (star(((0,0,0,2*i),1))&set(fixed)) for i in range(1,n))
    print('reduced kernel determinant',r,'N',n,len(support),[len(x) for x in probes],'diagonal incidence OK, separate spectator OK')
for n in [10,12,16,32,128]:check(n)
