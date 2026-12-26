"""Finite regression for BHN. Unit quaternion subgroup Q8, exact signed arithmetic."""
from itertools import product, combinations
import random, json
axes=range(4)
planes=list(combinations(axes,2))
def inv(q): return q if abs(q)==1 else -q
def mul(x,y):
    a,b=abs(x),abs(y)
    z=(b if a==1 else a if b==1 else -1 if a==b else
       (9-a-b)*(1 if (a,b) in [(2,3),(3,4),(4,2)] else -1))
    return z if (x>0)==(y>0) else -z
def prod(xs):
    z=1
    for x in xs:z=mul(z,x)
    return z
def step(x,i,n=1,L=None):
    a=list(x);a[i]+=n
    if L:a[i]%=L
    return tuple(a)
def edges(p,L=None):
    x,i,j=p
    return [(x,i),(step(x,i,L=L),j),(step(x,j,L=L),i),(x,j)]
def energy(U,p,L):
    a,b,c,d=(U[e] for e in edges(p,L))
    z=prod([a,b,inv(c),inv(d)])
    return 1-(z if abs(z)==1 else 0)
def check(L):
    rng=random.Random(20261226+L)
    V=L**4
    sites=list(product(range(L),repeat=4))
    P={(x,i,j) for x in sites for i,j in planes}
    E={(x,i) for x in sites for i in axes}
    U={e:rng.choice([-4,-3,-2,-1,1,2,3,4]) for e in sorted(E)}
    g={}
    for x in sites:
        if x[0]==0:g[x]=1
        else:
            y=step(x,0,-1)
            g[x]=mul(g[y],U[y,0])
    W={(x,i):prod([g[x],U[x,i],inv(g[step(x,i,L=L)])]) for x,i in E}
    fixed={(x,0) for x in sites if x[0]<L-1}
    assert all(W[e]==1 for e in fixed)
    assert len(E-fixed)==3*V+L**3
    assert all(energy(U,p,L)==energy(W,p,L) for p in P)
    assert sum(energy(W,p,L) for p in P)<=24*sum(1-(q if abs(q)==1 else 0) for q in W.values())
    assert sum(i==0 and x[0]<L-1 for x,i,j in P)==3*(V-L**3)
    # Incident infinite-lattice faces of the outgoing-link box.
    incident=P|{(step(x,k,-1),i,j) for x,i,j in P for k in (i,j) if x[k]==0}
    outside={p for p in incident if not set(edges(p))<=E}
    wrap={p for p in P if not set(edges(p))<=E}
    assert len(outside)+len(wrap)==36*L**3-12*L**2
    centers=list(product(range(1,L-1,2),repeat=4))
    D={(y,0,i) for x in centers for i in (1,2,3) for y in (x,step(x,i,-1))}
    assert len(D)==6*len(centers) and not D&wrap and len(centers)*256>=V
    def cells(p):
        x,i,j=p
        a,b=[k for k in axes if k not in (i,j)]
        return {step(step(x,a,r,L),b,s,L) for r,s in product((0,-1),repeat=2)}
    assert all(len(cells(p))==4 for p in P)
    # Starting with the six-face defect at the origin, force the selected
    # tile to double, along four axes consecutively. Check every intermediate tile.
    pattern={(step((0,0,0,0),i,a,L),0,i) for i in (1,2,3) for a in (0,-1)}
    widths=[1]*4
    doublings=0
    for axis in axes:
        while widths[axis]<L:
            h=widths[axis]
            selected=set()
            for x,i,j in pattern:
                k=(2*(x[axis]-h)+int(axis in (i,j)))%(2*L)
                if k==0 or k>=L:
                    selected.add((x,i,j))
                    selected.add((step(x,axis,2*(h-x[axis])-int(axis in (i,j)),L),i,j))
            widths[axis]*=2
            pattern=selected
            covered=set().union(*(cells(p) for p in pattern))
            assert all(x in covered for x in product(*(range(k) for k in widths)))
            doublings+=1
    assert 4*len(pattern)>=V
    checks=0
    for axis in axes:
        for h in range(L//2):
            def mirror(x,d):
                return step(x,axis,2*(h-x[axis])-d,L)
            def refl(p):
                x,i,j=p
                return mirror(x,int(axis in (i,j))),i,j
            T={(x,i):inv(U[mirror(x,1),i]) if i==axis else U[mirror(x,0),i] for x,i in E}
            plus=set();minus=set()
            for p in P:
                x,i,j=p
                k=(2*(x[axis]-h)+int(axis in (i,j)))%(2*L)
                if k<=L:plus.add(p)
                if k>=L or k==0:minus.add(p)
                assert refl(refl(p))==p and energy(U,p,L)==energy(T,refl(p),L)
                checks+=1
            def copy(A):
                return (A&D)|{refl(p) for p in A&D}
            assert len(copy(plus))+len(copy(minus))==2*len(D)
            assert {refl(p) for p in plus}==minus
    return dict(L=L,volume=V,stars=len(centers),boundary_faces=len(outside)+len(wrap),
                axial_variables=len(E-fixed),doublings=doublings,reflected_face_checks=checks)
if __name__=="__main__":
    assert mul(2,3)!=mul(3,2)
    print(json.dumps([check(4),check(8)],indent=2))
