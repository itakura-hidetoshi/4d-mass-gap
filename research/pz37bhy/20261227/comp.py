# Exact quaternion test of the alternative 12-element action, standard library only.
from random import Random
from itertools import product, permutations
from fractions import Fraction as F
from math import prod
I=(1,0,0,0)
def mul(p,q):
    a,b,c,d=p
    w,x,y,z=q
    return a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w
def inv(p):return (p[0],-p[1],-p[2],-p[3])
def chord2(p,q):return sum((x-y)**2 for x,y in zip(p,q))
def norm2(p):return sum(x*x for x in p)
def draw(r):
    p=tuple(r.randint(-4,4) for _ in range(4))
    return I if norm2(p)==0 else mul(p,p) if norm2(p)==1 else tuple(F(x,norm2(p)) for x in mul(p,p))
def encode(i,y):
    a,b=labels[i]
    return mul(mul(a,inv(y)),inv(b))
def decode(i,v):
    a,b=labels[i]
    return inv(mul(mul(inv(a),v),b))
def action(h,y):
    return tuple(decode(i,encode(h[i],y[h[i]])) for i in range(6))
def dd(v,i,j):
    return sum((chord2(v[j],v[l])-chord2(v[i],v[l]))/F(2) for l in range(6) if l not in (i,j))
def gen(i,j):
    def flip(x):return j//2 if x==i//2 else i//2 if x==j//2 else x
    return tuple(2*flip(l//2)+((l^i^j)&1) for l in range(6))
P=list(permutations(range(6),2))
G=set(gen(i,j) for i,j in P)|{tuple(2*p[i//2]+((i^s)&1) for i in range(6)) for p in permutations(range(3)) for s in (0,1)}
assert len(G)==12
r=Random(37)
for _ in range(4):
    labels=[(draw(r),draw(r)) for i in range(6)]
    y=tuple(draw(r) for i in range(6))
    v=tuple(map(encode,range(6),y))
    assert all(norm2(z)==1 for z in v)
    root=draw(r)
    outer=[(draw(r),draw(r)) for j in range(30)]
    def energy(z):
        return [chord2(mul(mul(a,z[j//5]),b),I)/F(2) for j,(a,b) in enumerate(outer)]
    u=max(energy(y)+[chord2(w,inv(root))/F(2) for w in v])
    for g in G:
        z=action(g,y)
        assert max(chord2(w,t) for w,t in zip(y,z))<=8*u
        assert max(energy(z))<=9*u
        for h in G:
            assert action(h,z)==action(tuple(g[h[l]] for l in range(6)),y)
    for i,j in P:
        g=gen(i,j)
        assert sum(l!=g[l] for l in range(6))==(4 if i%2==j%2 else 6)
        assert action(g,action(g,y))==y
        assert dd(tuple(v[l] for l in g),i,j)==-dd(v,i,j)
print("Exact: 576 compositions, 120 involutions and DD sign tests, 48 energy checks")
