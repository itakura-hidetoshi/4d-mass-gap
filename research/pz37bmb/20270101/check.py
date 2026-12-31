from fractions import Fraction as F
from random import Random
from math import sin,cos,tanh,pi
rng=Random(20270101)
def vec(n):return [F(rng.randrange(-30,31),7) for _ in range(n)]
def avg(p,x):return sum(i*j for i,j in zip(p,x))
def ctr(p,x):return [i-avg(p,x) for i in x]
def dot(p,x,y):return avg(p,[a*b for a,b in zip(x,y)])
for _ in range(250):
 n=rng.randrange(2,12)
 p=[rng.randrange(1,100) for i in range(n)]
 p=[F(i,sum(p)) for i in p]
 h=ctr(p,vec(n));y=ctr(p,vec(n));l=ctr(p,vec(n))
 I=dot(p,h,h)
 assert 2*dot(p,h,y)-dot(p,y,y)<=I
 assert dot(p,h,y)**2<=I*dot(p,y,y)
 assert 2*dot(p,h,h)-I==I
 # Refine each endpoint into two equally weighted internal states.
 s=[a+b*t for a,b in zip(h,l) for t in [-1,1]]
 u=[a for a in y for t in [-1,1]]
 q=[a/2 for a in p for t in [-1,1]]
 assert dot(q,s,s)-2*dot(q,s,u)+dot(q,u,u)==dot(p,l,l)+sum(a*(b-c)**2 for a,b,c in zip(p,h,y))
print('250 finite probability, variational and interior projection checks passed')
for n in range(1,26):
 for j in range(1,13):
  r=F(j,13)
  J=[r**(2*i+2)/(1-r*r) for i in range(n)]
  c=1/sum(1/t for t in J)
  assert c==r**(2*n)/(1-r**(2*n))
  d=vec(n);d[-1]+=1-sum(d)
  assert sum(t*(v-c/t)**2 for v,t in zip(d,J))==sum(t*v**2 for v,t in zip(d,J))-c
  assert (1-r)*J[0]<=F(1,2)
print('300 exact AR(1) and optimal taper checks passed')
for _ in range(150):
 s,D,L,y=vec(4)
 if D==L==0:continue
 x=D*s/(D*D+L*L)
 def cost(t):return (s-D*t)**2+(L*t)**2
 assert cost(x+y)==cost(x)+D**2*y**2+L**2*y**2
print('scalar normal equations passed')
# Midpoint quadrature of a smooth reversible kernel on the circle.
def growth(k,n):
 dt=2*pi/n; eps=.4
 f=[tanh(k*sin((i+.5)*dt)) for i in range(n)]
 w=-eps*k*dt*sum(f[:n//2])/2
 v=sum(a*a for a in f)/n
 # Direct lower bound on F_y by replacing 1+eps f(y)f(z) by 1+eps.
 out=0.
 for i,a in enumerate(f):
  mid=w+.5*eps*k*dt*a
  out+=((1-a*a)*cos((i+.5)*dt)*mid)**2/(1+eps)
  w+=eps*k*dt*a
 assert v>0 and abs(w+eps*k*dt*sum(f[:n//2])/2)<1e-7
 return out/n
for k in [4,8,16,32,64,128]:
 a=growth(k,32768); b=growth(k,65536)
 assert abs(a-b)<1e-4
 print('k=%d  quadrature of lower bound on relay ratio %.7f'%(k,b))
assert b>1
# One-step covariance transfer on a reversible two-state chain, nonconstant tangent map.
# Compare the conditional recursion to explicit path enumeration.
from itertools import product
for k in range(1,41):
 u,v=F(k,55),F(42-k,57)
 p=[[1-u,u],[v,1-v]]
 pi0=[v/(u+v),u/(u+v)]
 L=[[F(2,3),F(-1,2)],[F(3,4),F(1,4)]]
 M=[F(1,4),F(1)]
 for n in range(1,7):
  M=[sum(p[y][x]*L[x][y]**2*M[x] for x in range(2)) for y in range(2)]
  raw=[F(0),F(0)]
  for t in product(range(2),repeat=n+1):
   x=t[0]
   z=pi0[x]*[F(1,4),F(1)][x]
   for y in t[1:]:
    z*=p[x][y]*L[x][y]**2
    x=y
   raw[x]+=z
  assert all(M[y]*pi0[y]==raw[y] and M[y]<=1 for y in range(2))
print('240 exact reverse covariance tests passed')
