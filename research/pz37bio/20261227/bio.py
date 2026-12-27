"""Finite exact checks. These do not assert anything about an infinite Wilson sequence."""
from fractions import Fraction as Q
from itertools import product

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def sq(x):
    return dot(x,x)
def P(x,i):
    z=list(x)
    z[i]=z[i+1]=(x[i]+x[i+1])/2
    return tuple(z)

def weighted_sq(w,x):
    return sum(a*b*b for a,b in zip(w,x))/sum(w)
def proj(w,x,i):
    z=list(x)
    ratio=w[i+1]/w[i]
    z[i]=z[i+1]=(x[i]+ratio*x[i+1])/(1+ratio)
    return tuple(z)
pairs=0
for w in [(1,1,1,1),(1,2,3,4),(8,4,2,1),(1,9,1,9)]:
    w=tuple(map(Q,w))
    M=lambda x:weighted_sq(w,x)
    for h in product(map(Q,range(-2,3)),repeat=4):
        for i,j in product(range(3),repeat=2):
            p=proj(w,h,i)
            assert proj(w,p,i)==p
            q=proj(w,p,j)
            u=tuple(2*b-a for a,b in zip(h,q))
            assert M(h)-M(q)==M(sub(h,p))+M(sub(p,q))
            assert M(sub(h,u))-2*M(sub(q,u))==2*M(sub(h,q))
            assert M(q)+M(sub(h,p))<=M(h)
            pairs+=1
print("weighted tests",pairs)
for n in [4,8,16,32,64,128]:
    x=tuple(Q(2*i+1-n) for i in range(n))
    assert sum(x)==0
    ratio=max(sq(sub(x,P(x,i))) for i in range(n-1))/sq(x)
    assert ratio==Q(6,n*(n*n-1))
    print(n,ratio)
# branching cost check at log 6, log 7, log 5
for k in range(17):
    assert Q(6,7)**k <= 1 == Q(6,6)**k <= Q(6,5)**k
