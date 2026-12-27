"""Small deterministic checks of the BIS formulas, independent of Lean."""
from fractions import Fraction as Q
from itertools import product
from math import exp
weights=(1,2,4,8)
T=((1,0,3,2),(0,2,1,3))
obs=(0,2,3,1)
x=range(4)
pairs=list(product(x,repeat=2))
g={(u,v):Q(abs(obs[u]-obs[v])) for u,v in pairs}
def step(i,u,v,d):
    t=T[i]
    a,b=Q(weights[t[u]],weights[u]),Q(weights[t[v]],weights[v])
    return (max(b-a,0)*d[u,t[v]]+max(a-b,0)*d[t[u],v]+(min(a,b)+a*b)*d[t[u],t[v]])/(max(a,b)+a*b)
for n in range(120):
    h={p:max(g[p],step(n%2,*p,g)) for p in pairs}
    assert all(g[u,v]<=h[u,v]<=3 and h[u,v]==h[v,u] for u,v in pairs)
    assert all(h[u,u]==0 for u in x)
    g=h
print('Bellman sweeps',120,'remaining defect',float(max(step(i,*p,g)-g[p] for i in range(2) for p in pairs)))
def norm(x):
    return sum(w*a*a for w,a in zip(weights,x))
for word in product(range(2),repeat=9):
    f=tuple(map(Q,obs))
    initial=norm(f)
    budget=0
    for i in word:
        t=T[i]
        h=tuple((weights[u]*f[u]+weights[t[u]]*f[t[u]])/(weights[u]+weights[t[u]]) for u in x)
        loss=norm(tuple(a-b for a,b in zip(f,h)))
        assert norm(f)==norm(h)+loss
        budget+=loss/norm(f)
        assert norm(h)<=initial*exp(-budget)+1e-12
        f=h
print('projection words',512)
