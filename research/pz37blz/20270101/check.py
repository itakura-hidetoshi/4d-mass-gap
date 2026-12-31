"""Exact tests for the BLZ paper. No fitted Wilson data."""
from fractions import Fraction as F
from math import ceil
from random import Random
rng=Random(20270101)
def mul(p,q):
 a,b,c,d=p
 e,f,g,h=q
 return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f
def inv(p):
 a,b,c,d=p
 return a,-b,-c,-d
def unit():
 x=[rng.randrange(-7,8) for _ in range(3)]
 r=sum(i*i for i in x)
 return (F(1-r,1+r),*(F(2*i,1+r) for i in x))
def norm2(p): return sum(t*t for t in p)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def scale(t,v): return tuple(t*i for i in v)
for _ in range(500):
 x,y,a,b=[unit() for _ in range(4)]
 assert mul(inv(mul(a,x)),mul(b,y))==mul(mul(inv(x),mul(inv(a),b)),y)
 v=(0,*x[1:])
 i,j=F(rng.randrange(20),20),F(rng.randrange(20),20)
 dx,dy=scale(i,mul(v,x)),scale(j,mul(v,y))
 dd=2*dot(dx,dy)-(i*i+j*j)*norm2(v)*dot(x,y)
 assert dd==-(i-j)**2*norm2(v)*dot(x,y)
 beta=4+F(rng.randrange(50000),137)
 n=ceil(20*beta)
 t=n*F(3,2)/beta
 assert 30<=t<=32 and 2*beta/(3*n)<=F(1,30)
 assert 1+(F(1,5)+F(1,20))**2<=F(16,15)
 assert sum(F(k,17)**2 for k in range(-16,17))+1==F(2*17**2+1,3*17)
print('500 rational SU(2) edge, second derivative, time and residual checks passed')
# Reversible finite joint arrays; d,e are algebraic surrogates for score tests.
for _ in range(100):
 f=[-1,-1,0,2]
 # normalize by working with marginal weights 2,2,6,2 => variance 1
 w=[F(j,12) for j in [2,2,6,2]]
 rho=F(rng.randrange(1,100),100)
 m=sum(j**3*p for j,p in zip(f,w))
 assert sum(j*j*p for j,p in zip(f,w))==1
 R=1-rho*rho
 for n in [1,2,5,40]:
  r=rho**n
  assert (2*r*r/(1-r*r)<=F(1,15))==(31*r*r<=1)
 # Verify centered cubic marginal identity in a non-eigen model.
 q=[[rho*w[i]*(i==j)+(1-rho)*w[i]*w[j] for j in range(4)] for i in range(4)]
 z=F(1,1000)
 q[1][2]+=z;q[2][1]+=z;q[1][1]-=z;q[2][2]-=z
 def E(fn): return sum(q[i][j]*fn(f[i],f[j]) for i in range(4) for j in range(4))
 r=E(lambda x,y:x*y)
 h=[sum(q[i][j]*f[j] for j in range(4))/w[i]-r*f[i] for i in range(4)]
 assert E(lambda x,y:(x+y)*((x-y)**2-2*(1-r)))==2*(1-r)*m-2*sum(p*x*x*y for p,x,y in zip(w,f,h))
 assert E(lambda x,y:((x-y)**2-2*(1-r))**2)==E(lambda x,y:(x-y)**4)-4*(1-r)**2
print('100 reversible arrays, 400 Gaussian endpoint tests passed')
for n in range(1,101):
 w=[F(1)]+[2*F(n-j,n)**2 for j in range(1,n+1)]
 assert sum(w)==F(2*n*n+1,3*n)<=n
 assert 1+sum(abs(a-b) for a,b in zip(w,w[1:]))<=4
 for t in (F(-1),F(-3,7),F(0),F(8,9),F(1)):
  assert sum(a*t**j*(1-t) for j,a in enumerate(w))==1+sum((w[j]-w[j-1])*t**j for j in range(1,n+1))
print('500 signed spatial summation checks passed')
