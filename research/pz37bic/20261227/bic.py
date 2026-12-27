"""Exact finite checks only. No sampling claim for a Gibbs measure."""
from fractions import Fraction as Q
from itertools import product
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(x):
    return (x[0],-x[1],-x[2],-x[3])
def E(x,y):
    return 1-mul(inv(x),y)[0]
def q(t,k):
    return tuple([Q(1-t*t,1+t*t)]+[Q(2*t,1+t*t)*int(i==k) for i in range(3)])
one=q(0,0)
cases=0
for scale in (1,4,17,100):
    v=[q(Q(i-2,scale),i%3) for i in range(6)]
    A,B=v[0],v[4]
    for i,j in product(range(6),repeat=2):
        if i==j:continue
        S=set(range(6))-{i,j}
        d=sum(E(v[j],v[l])-1 for l in S)
        for y in v+[one]:
            z=v.copy()
            z[i]=mul(mul(A,inv(y)),inv(B))
            dd=sum(E(z[j],z[l])-E(z[i],z[l]) for l in S)
            assert dd==d+sum(mul(y,mul(mul(inv(A),z[l]),B))[0] for l in S)
            L=sum(E(one,x) for x in z)
            assert d*d>=16-128*L and abs(dd)<=16*L
            cases+=1
for n in range(2,6):
    L=2*n
    box=set(product(range(L),repeat=4))
    for z in product(range(1,L-1),repeat=4):
        for k,s in product(range(1,4),(-1,1)):
            p=tuple(z[i]+min(s,0)*(i==k) for i in range(4))
            for d in (0,k):
                x=tuple(p[i]+(i==d) for i in range(4))
                assert x in box and tuple(t%L for t in x)==x
for start in range(-9,10):
    x=start
    for step in range(40):
        center=x+1
        x=center+1
        assert x==start+2*(step+1)
flow=[(0,1,3),(1,2,2),(2,0,-1)]
net=[sum(w*((a==k)-(b==k)) for a,b,w in flow) for k in range(3)]
assert any(net)
for vals in product(range(-4,5),repeat=3):
    total=sum((vals[a]-vals[b])*w for a,b,w in flow)
    assert total==sum(x*y for x,y in zip(vals,net))
    assert abs(total)<=4*sum(map(abs,net))
print(cases,"DD checks, star lifts, escape, nonzero flow OK")
