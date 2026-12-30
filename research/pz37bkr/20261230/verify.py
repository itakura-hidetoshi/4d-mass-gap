"""Exact finite tests of exchange algebra and finite gauge averaging. No asymptotic inference."""
from fractions import Fraction as Q
from itertools import product
from math import sqrt
from random import Random
rng=Random(20261230)
def mul(p,q):
    a,b,c,d=p;w,x,y,z=q
    return a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w
def unit():
    a,b,c=[rng.randint(-20,20) for _ in range(3)]
    n=a*a+b*b+c*c
    return tuple(Q(t,1+n) for t in (1-n,2*a,2*b,2*c))
def mean(p,x):return sum(a*b for a,b in zip(p,x))
for _ in range(100):
    q=unit()
    orbit=[mul(tuple(int(i==j) for i in range(4)),q) for j in range(4)]
    assert tuple(sum(col)/4 for col in zip(*(mul(e,e) for e in orbit)))==(Q(-1,2),0,0,0)
    n=rng.randint(2,9)
    w=[rng.randint(1,32) for _ in range(n)]
    p=[Q(x,sum(w)) for x in w]
    f=[Q(rng.randint(-20,20),rng.randint(1,8)) for _ in w]
    tau=Q(rng.randint(1,8),10);eps=Q(rng.randint(0,10),10)
    x=[u-mean(p,f) for u in f]
    s=[u/(tau+abs(u)) for u in x]
    r=[1+eps*(u-mean(p,s))/2 for u in s]
    mass=[Q(0)]*n
    for i,j in product(range(n),repeat=2):
        a=(1+eps*(s[j]-s[i])/2)/2
        assert 0<=a<=1
        mass[i]+=p[i]*p[j]*(1-a)
        mass[j]+=p[i]*p[j]*a
    assert mass==[a*b for a,b in zip(p,r)] and sum(mass)==1
    assert min(r)>=1-eps and max(r)<=1+eps
    assert mean(p,[sqrt(v) for v in r])+1e-12>=sqrt(1-eps)
    assert mean(mass,f)-mean(p,f)==eps*mean(p,[a*b for a,b in zip(x,s)])/2>=eps*(mean(p,map(abs,x))-tau)/2
    z=[rng.randint(-9,9) for _ in w]
    y=[mean(row,z) for row in product([-1,1],repeat=n)]
    A=sum(t*t for t in z)
    assert sum(t**4 for t in y)==len(y)*(3*A*A-2*sum(t**4 for t in z))
    assert 3*n*sum(map(abs,y))**2>=len(y)**2*sum(map(abs,z))**2
print('100 exact exchange, Q8 average and sign-moment cases passed; sqrt checked numerically')
