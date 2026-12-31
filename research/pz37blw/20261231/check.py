from fractions import Fraction as F
from random import Random
import numpy as np
rng=Random(37023)
def add(*a):return tuple(map(sum,zip(*a)))
def neg(x):return tuple(-v for v in x)
def sub(x,y):return add(x,neg(y))
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def comm(x,y):return sub(mul(x,y),mul(y,x))
def vec():return (0,*(rng.randint(-6,6) for _ in range(3)))
def hess(b):
 return add(*(mul(x,x) for x in b),*(mul(x,y) for i,x in enumerate(b) for y in b[i+1:] for _ in range(2)))
cnt=0
for _ in range(500):
 P=tuple(F(rng.choice([-1,1]),2) for j in range(4))
 x,y,z,w=[vec() for _ in range(4)]
 t=mul(mul(P,x),(P[0],)+tuple(-u for u in P[1:]))
 v=[x,y,z,w,t]
 E=[vec() for _ in range(4)]
 G=[sub(p,q) for p,q in zip(v,v[1:])]
 B=[add(g,e) for g,e in zip(G,E)]
 C=[sub(comm(add(p,q),e),comm(p,q)) for p,q,e in zip(v,v[1:],E)]
 res=add(hess(B),*C)
 assert mul(res,P)[0]==mul(hess(E),P)[0]
 if mul(hess(B),P)[0]!=mul(hess(E),P)[0]:cnt+=1
print('500 exact twisted SU(2) Hessian tests. Frozen mismatch count',cnt)
N=np.random.default_rng(37)
err=0.
for _ in range(120):
 D=N.normal(size=(30,11));D[:,10]=D[:,1]-D[:,2]
 v=N.normal(size=30);g=N.normal(size=30)
 proj=lambda x:D@np.linalg.lstsq(D,x,rcond=None)[0]
 z=v-proj(v);h=g-proj(g)
 err=max(err,abs(z@h-v@h),abs(z@proj(v)),abs(v@v-z@z-proj(v)@proj(v)))
assert err<1e-10
print('120 rank-deficient projections. Maximum absolute discrepancy',err)
for _ in range(250):
 K=N.uniform(.2,1,(7,7));K=(K+K.T)/2
 u=N.uniform(.5,2,7);u/=u.sum()
 d=K*u;d/=d.sum(axis=1,keepdims=True)
 w=N.normal(size=7)
 assert np.min(d-.2*u)>-1e-12 and np.ptp(d@w)<=.8*np.ptp(w)+1e-12
print('250 normalized transfer tests.')
t=F(1,5);s=F(1,10);r=F(1);b=F(3,1000)
d=F(16,15)-r-s*t
assert 2*b<d*t<4*b
for N in range(1,1001):
 a=F(1,N)
 if a<=min(t/2,(d*t-2*b)/d):
  n=t//a
  assert r+s*n*a+2*b/(a*n)<=F(16,15)
print('Rounded window check up to N=1000. Surrogates only.')
