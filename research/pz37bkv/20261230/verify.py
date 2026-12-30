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
from fractions import Fraction as Q
for m in range(2,28):
    for j in range(m):
        for d in range(2*m):
            def theta(d,j):return -d%(2*m),(j+d)%m
            def P(d,j):return ((d+1)%(2*m),j)
            def Qedge(d,j):return ((d+1)%(2*m),(j-1)%m)
            def Pinv(d,j):return ((d-1)%(2*m),j)
            def Qinv(d,j):return ((d-1)%(2*m),(j+1)%m)
            v=d,j
            assert theta(*theta(*v))==v
            assert (theta(*v)==v)==(d in (0,m))
            assert theta(*P(*v))==Qinv(*theta(*v))
            assert theta(*Qedge(*v))==Pinv(*theta(*v))
            if d in (0,m):
                assert Qinv(*P(*v))==P(*Qinv(*v))==(d,(j+1)%m)
                assert theta(*P(*v))==Qinv(*v)
for k in range(1,6):
    H=range(1<<k)
    W=[(x*x+7*x)%13+1 for x in H]
    F=[Q((x*7)%11-5,2) for x in H]
    Z=sum(W)
    for x in H:
        assert sum(W[h^x]*F[h^x] for h in H)==sum(W[h]*F[h] for h in H)
    p=[Q(w,Z) for w in W]
    psi=lambda x:x/(Q(1,10)+abs(x))
    R=[1+sum(p[y]*psi(F[x]-F[y]) for y in H)/2 for x in H]
    assert all(Q(1,2)<=r<=Q(3,2) for r in R)
    assert sum(p[x]*R[x] for x in H)==1
    g=sum(p[x]*F[x]*(R[x]-1) for x in H)
    assert g==sum(p[x]*p[y]*(F[x]-F[y])*psi(F[x]-F[y])/4 for x in H for y in H)
    assert g>=(sum(p[x]*p[y]*abs(F[x]-F[y]) for x in H for y in H)-Q(1,10))/4
print('Both oriented arcs and weighted orbit/replica identities passed')
# Local 4D incidence for the disjoint pair construction, on Z^4.
def move(x,i,h=1):return tuple(t+(h if d==i else 0) for d,t in enumerate(x))
def edges(x,i,j):
    return frozenset([(x,i),(move(x,i),j),(move(x,j),i),(x,j)])
def star(e):
    x,i=e
    return {edges(y,i,j) for j in range(4) if j!=i for y in (x,move(x,j,-1))}
pairs=[((x,1),(move(x,2),1)) for x in [(0,0,0,2*i) for i in range(24)]]
C=set(sum(pairs,()))
seen=set()
for e,f in pairs:
    a,b=star(e),star(f)
    assert len(a)==len(b)==6 and len(a|b)==11
    assert not seen & (a|b)
    seen|=a|b
    fixed=set().union(*(a-b))-{e}
    assert len(fixed)<=15 and not fixed&C
for sq in seen:
    assert len({(i,(sum(x)-x[i])%2) for x,i in sq})==4
print('24 pairs, six staples, exterior links and eight colors passed')
for m in range(1,90):
    v=[i for i in range(m)]+[m if i==0 else 2*m-i for i in range(m)]
    s=[i for i in range(m)]+[2*m-1-i for i in range(m)]
    assert sorted(v)==sorted(s)==list(range(2*m))
for N in (1,2,8,24):
    moving=[]
    D=[]
    for n in range(N):
        x=(0,0,0,2*n)
        D.append((x,1))
        moving.extend([(move(x,2),1),(move(x,0,2),1)])
    touch=set()
    for e in moving:
        assert not touch&star(e)
        touch|=star(e)
        assert len(star(e))==6
    for i,e in enumerate(D):
        assert len(star(e)&touch)==1 and len(star(e)&star(moving[2*i]))==1
        for f in star(e):assert f&set(D)=={e}
# Exact diagonal subgroup orbit: theta'=sin(phi), phi'=-sin(theta).
# Generator normalized by 6*abs(beta), with time orientation chosen accordingly.
from math import pi,log,tan,cos,sin,sqrt
from scipy.integrate import solve_ivp
from scipy.special import ive
t=2*log(tan(3*pi/8))
z=solve_ivp(lambda t,x:[sin(x[1]),-sin(x[0])],(0,t),[pi/4,3*pi/4],rtol=1e-12,atol=1e-14)
assert z.success and abs(z.y[0,-1]-3*pi/4)<1e-10 and abs(z.y[1,-1]-pi/4)<1e-10
assert max(abs(cos(x)+cos(y)) for x,y in zip(*z.y))<1e-10
for b in [1/6912,0.1,1.,10.]:
    def mean(a):
        r=sqrt(26+10*cos(a))
        return ive(2,b*r)/ive(1,b*r)*(1+5*cos(a))/r
    assert mean(pi/4)>0>mean(3*pi/4)
    print('b',b,'unscaled projected shift',mean(pi/4)-mean(3*pi/4))
print('Layer indexing and constant-action Wilson orbit passed')
