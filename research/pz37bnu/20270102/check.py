from fractions import Fraction as Q
import json

u = [Q(i,100) for i in (-90,-89,89,90)]
F = [-1,-1,1,1]
P = [[(1+x*y)/4 for y in u] for x in u]
assert all(sum(row)==1 and min(row)>0 for row in P)
alpha=max(abs(P[i][k]/P[i^1][k]-1) for i in range(4) for k in range(4))
assert alpha<=Q(1,4)
def dot(x,y): return sum(a*b for a,b in zip(x,y))*Q(1,4)
def sub(x,y): return [a-b for a,b in zip(x,y)]
def T(x): return [4*dot(row,x) for row in P]
def d(x): return dot(x,sub(x,T(x)))
out = {}
for m in [1,2,4,16,256,4096]:
    a=m*dot(F,u)/(1+m-m*dot(u,u))
    g=[(x+a*y)/(1+m) for x,y in zip(F,u)]
    v=T(g)
    assert [(1+m)*x-m*y for x,y in zip(g,v)]==F
    h=[(v[i]+v[i^1])/2 for i in range(4)]
    err=sub(v,h)
    assert dot(err,err)<=alpha**2*d(g)
    G=[(x+m*y)/(1+m) for x,y in zip(F,h)]
    J=dot(g,F)
    phi=2*dot(G,F)-dot(G,G)-m*d(G)
    assert J-phi==dot(sub(G,g),sub(G,g))+m*d(sub(G,g))
    assert 7*J/8<=phi<=J
    out[m]={"J":str(J),"trial_ratio":str(phi/J)}
print(json.dumps({"alpha":str(alpha),"models":out},indent=2))
