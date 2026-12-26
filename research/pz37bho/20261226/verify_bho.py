"""Exact finite checks for BHO. Not a Haar integration or an infinite-volume proof."""
from itertools import combinations, product
from fractions import Fraction as F
from collections import Counter
import json

def geometry(L):
    assert L>=4 and L&(L-1)==0
    # A product tile is a tuple of cyclic intervals. Verify the factor
    # that changes, with the other three intervals left arbitrary.
    widths=[1<<j for j in range(L.bit_length())]
    intervals=[(a,w) for w in widths for a in range(L if w<L else 1)]
    checked=0
    for a,w in intervals:
        if w==L:continue
        a0={(a+j)%L for j in range(w)}
        b={(2*a-1-x)%L for x in a0}
        assert not (b&a0) and len(b)==len(a0)
        assert b|a0=={(a+j)%L for j in range(-w,w)}
        assert all((x-a)%L < L//2 for x in a0)
        checked+=1
    # Site cut at 0; arbitrary cut offsets are translates. Count all
    # plaquette incidences by axis, ordered coordinate and two-plane.
    boundary=0
    for axis in range(4):
        def side(x,d):
            t=(2*x+(axis==d))%(2*L)
            return 0 if t in (0,L) else (1 if t<L else -1)
        for x in range(L):
            for i,j in combinations(range(4),2):
                s={side(x,i),side(x,j),side(x+(axis==i),j),side(x+(axis==j),i)}
                assert not {-1,1}<=s
                if s=={0}:
                    boundary+=1
                    assert axis not in (i,j) and x in (0,L//2)
    assert boundary==24
    # Enumerate the atypical faces for each pair by the two active
    # coordinates. Each pattern has L^2 transverse translates.
    inf=per=0
    for i,j in combinations(range(4),2):
        for x,y in product(range(-1,L),repeat=2):
            inside=lambda u,v:0<=u<L and 0<=v<L
            flags=(inside(x,y),inside(x+1,y),inside(x,y+1))
            if not all(flags):
                inf+=any(flags)*L**2
                per+=flags[0]*L**2
    assert inf==24*L**3-6*L**2 and per==12*L**3-6*L**2
    return dict(L=L,interval_extensions=checked,tile_axis_extensions=4*checked*len(intervals)**3,
                infinite_boundary=inf,periodic_boundary=per,shared_faces_per_cut=6*L**3)

def inv(q):return q if abs(q)==1 else -q
def mul(x,y):
    a,b=abs(x),abs(y)
    z=b if a==1 else a if b==1 else -1 if a==b else (9-a-b)*(1 if (a,b) in ((2,3),(3,4),(4,2)) else -1)
    return z if (x>0)==(y>0) else -z
Q=(-4,-3,-2,-1,1,2,3,4)
def triangular():
    assert mul(2,3)!=mul(3,2)
    rows=Counter()
    for seq in product(Q,repeat=4):
        diff=(seq[0],)+tuple(mul(inv(a),b) for a,b in zip(seq,seq[1:]))
        rec=[diff[0]]
        for d in diff[1:]:rec.append(mul(rec[-1],d))
        assert tuple(rec)==seq
        rows[diff[1:]]+=1
    assert len(rows)==8**3 and set(rows.values())=={8}
    return dict(inputs=8**4,increments=len(rows),fiber_size=8)
def projections():
    mass=[F(i+1,36) for i in range(8)]
    def norm(f):return sum(m*x*x for m,x in zip(mass,f))
    def project(f,i):
        g=list(f)
        g[i]=g[i+1]=(mass[i]*f[i]+mass[i+1]*f[i+1])/(mass[i]+mass[i+1])
        return g
    count=0
    for f in product((0,1),repeat=8):
        loss=F(0)
        for i in range(7):
            g=project(f,i)
            assert g==project(g,i)
            r=norm([x-y for x,y in zip(f,g)])
            assert norm(f)-norm(g)==r
            loss+=r/7
        assert (loss==0)==(len(set(f))==1)
        count+=1
    return dict(binary_tests=count,involutions=7)
if __name__=="__main__":
    print(json.dumps(dict(geometry=[geometry(L) for L in (4,8,16,32,64)],
                          Q8=triangular(),finite_path=projections()),indent=2))
