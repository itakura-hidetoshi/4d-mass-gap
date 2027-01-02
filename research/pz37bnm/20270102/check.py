"""Exact BNM checks on rational unit quaternions and two-dimensional forms."""
from fractions import Fraction as Q
from random import Random
from itertools import product
import json
rng=Random(70102)
def unit():
    x,y,z=(Q(rng.randint(-6,6),7) for _ in range(3))
    s=x*x+y*y+z*z
    return tuple(t/(1+s) for t in (1-s,2*x,2*y,2*z))
def mul(p,q):
    a,b,c,d=p
    e,f,g,h=q
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e
def inv(p):
    a,b,c,d=p
    return a,-b,-c,-d
def conj(u,p):
    return mul(mul(u,p),inv(u))
def dot(v,w):
    return sum(a*b for a,b in zip(v,w))
def trans(A):
    return list(zip(*A))
def mm(A,B):
    return [[dot(a,b) for b in trans(B)] for a in A]
def solve(A,B):
    M=[list(a)+list(b) for a,b in zip(A,B)]
    for i in range(3):
        j=next(j for j in range(i,3) if M[j][i])
        M[i],M[j]=M[j],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for j in range(3):
            if i!=j:
                M[j]=[a-M[j][i]*b for a,b in zip(M[j],M[i])]
    return [r[3:] for r in M]
good=bad=0
while good<100:
    u=unit()
    p,q=([unit() for _ in range(3)] for _ in range(2))
    X,Y=([a[1:] for a in l] for l in (p,q))
    cross=[[a[0]*b[0]-mul(a,conj(u,b))[0] for b in q] for a in p]
    R=trans([conj(u,(0,)+v)[1:] for v in [(1,0,0),(0,1,0),(0,0,1)]])
    assert mm(mm(X,R),trans(Y))==cross
    try:
        recovered=trans(solve(Y,trans(solve(X,cross))))
    except StopIteration:
        bad+=1
        continue
    assert recovered==list(map(tuple,R))
    good+=1
    for a,b in product(p,q):
        assert 2*a[0]*b[0]==mul(a,b)[0]+mul(a,inv(b))[0]
        assert conj(u,a)==conj(tuple(-x for x in u),a)
count=0
for i,j,k in product(range(-3,4),repeat=3):
    A,B,C=Q(10+i),Q(10+j),Q(k)
    if A+B+2*abs(C)>20: continue
    for x,y in product(range(-3,4),repeat=2):
        assert x*x*A+y*y*B+2*x*y*C>=4*(x*x+y*y)
        count+=1
for n in range(1,11):
    for v in product((-1,1),repeat=n):
        s=sum(v)
        assert s*s<=n*dot(v,v)
print(json.dumps(dict(seed=70102,edge_frames=good,singular=bad,trace_pairs=900,span=count,
    rms=2046,wilson_sampling=False),indent=2))
