"""Exact finite examples of projection identities and obstructions. Not Wilson sampling."""
from fractions import Fraction as F
from itertools import product
w=[1,2,4,7]
def ip(x,y):
    return sum(F(a*b*c,sum(w)) for a,b,c in zip(w,x,y))
def sub(x,y):
    return [i-j for i,j in zip(x,y)]
def P(f,t):
    return [F(w[i]*f[i]+w[j]*f[j],w[i]+w[j]) for i,j in enumerate(t)]
swaps=[(1,0,2,3),(0,2,1,3),(0,1,3,2)]
count=0
for x in product(range(-2,3),repeat=4):
    g=(1,3,2,7)
    ys=[]
    for t in swaps:
        p=P(x,t)
        assert P(p,t)==p and ip(x,P(g,t))==ip(p,g)
        y=sub(x,p)
        assert ip(x,x)==ip(p,p)+ip(y,y)
        ys.append(y)
    point=[max(Y[i]**2 for Y in ys) for i in range(4)]
    assert ip(point,[1]*4)<=3*max(ip(y,y) for y in ys)
    mean=ip(x,[1]*4)
    r=sub(x,[mean]*4)
    # Synthesize the centered function by three adjacent pair residuals.
    z=[0]*4
    for i,t in enumerate(swaps):
        mass=sum(w[k]*r[k] for k in range(i+1))
        a=[0]*4
        a[i]=mass/w[i]
        a[i+1]=-mass/w[i+1]
        z=[u+v for u,v in zip(z,sub(a,P(a,t)))]
    assert z==r
    count+=1
print(count,"weighted projection and synthesis checks")
edges=[(0,1),(1,2),(2,0),(1,1)]
def flux(wt):
    return [sum(a*((i==k)-(j==k)) for (i,j),a in zip(edges,wt)) for k in range(3)]
cycle=[3,3,3,7]
best=0
for wt in product(range(-2,6),repeat=4):
    total=sum(map(abs,flux(wt)))
    dist=sum(abs(a-b) for a,b in zip(wt,cycle))
    assert total<=2*dist
    if dist:best=max(best,F(total,dist))
assert best<2  # the loop weight 7 is outside this grid
single=[4,3,3,7]
assert sum(map(abs,flux(single)))==2*sum(abs(a-b) for a,b in zip(single,cycle))==2
print(8**4,"flux perturbations; single-edge perturbation attains factor 2")
