"""Finite exact checks of algebra and normalization only. No Wilson scaling inference."""
from itertools import product
from fractions import Fraction as Q

def proj(x, weights, a, b):
    y=list(x)
    y[a]=y[b]=(weights[a]*x[a]+weights[b]*x[b])/(weights[a]+weights[b])
    return y

def inner(x,y,w):
    return sum(a*b*c for a,b,c in zip(x,y,w))

def diff(x,y):
    return [a-b for a,b in zip(x,y)]

def verify():
    pairs=loss_only_second=nonzero=0
    g=[1,1,1,-1]
    for w in product((1,2,4),repeat=4):
        for u in product((-1,0,1),repeat=4):
            x=list(map(Q,u))
            p=proj(x,w,0,1)
            q=proj(p,w,1,2)
            assert inner(x,g,w)==inner(q,g,w)
            first=inner(diff(x,p),diff(x,p),w)
            second=inner(diff(p,q),diff(p,q),w)
            assert inner(x,x,w)==inner(q,q,w)+first+second
            pairs+=1
            loss_only_second+=first==0<second
            nonzero+=inner(x,g,w)!=0
    cases=zero=0
    for w in product(range(-2,3),repeat=6):
        # Oriented 6-cycle, one plaquette.
        d=[w[i]-w[i-1] for i in range(6)]
        assert sum(d)==0
        assert sum(map(abs,d))==2*sum(max(a,0) for a in d)
        cases+=1
        zero+=sum(map(abs,d))==0
    n=0
    for e in product(range(4),repeat=6):
        m=sum(l*(l+2)*x for l,x in enumerate(e))
        for N in range(7):
            assert (N+1)**2*sum(e[N:])<=sum(e)+m
            n+=1
    print(dict(pairs=pairs,loss_only_second=loss_only_second,nonzero=nonzero,flows=cases,balanced=zero,tails=n))
if __name__=='__main__': verify()
