"""Exact finite examples only. No Wilson-law or infinite-volume inference."""
from fractions import Fraction as Q
from itertools import product
def proj(x,u):
    t=sum(a*b for a,b in zip(x,u))/sum(b*b for b in u)
    return tuple(t*b for b in u)
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def sq(x):
    return sum(a*a for a in x)
def check():
    count=steps=worst=0
    for a,b,h in product(range(-4,5),range(-4,5),range(1,9)):
        x=(Q(a),Q(b))
        dirs=[(1,0),(h,1)]
        eps=Q(1,4)
        n=0
        y=x
        while True:
            loss,z=max((sq(sub(y,proj(y,u))),proj(y,u)) for u in dirs)
            if loss<eps**2: break
            assert sq(z)+loss==sq(y)
            n+=1
            y=z
            assert n*eps**2+sq(y)<=sq(x)
        count+=1
        steps+=n
        worst=max(worst,n)
    # Small residuals alone cannot give a universal half-distance threshold.
    for h in range(3,101):
        x=(Q(1),Q(0))
        assert sq(sub(x,proj(x,(h,1))))<Q(1,h*h)
        assert sq(x)==1
    trials=0
    for r in product([Q(0),Q(1,2),Q(1)],repeat=7):
        a=Q(1,2)
        V=[Q(0)]
        for d in r: V.append(V[-1]+d-a)
        assert (V[-1]>=0)==(sum(r)>=len(r)*a)
        trials+=1
    matrices=0
    for a,b,c in product(range(-12,13),repeat=3):
        assert abs(a-b)<=abs(a-c)+abs(b-c)
        matrices+=1
    print(count,steps,worst,trials,matrices)
if __name__=="__main__": check()
