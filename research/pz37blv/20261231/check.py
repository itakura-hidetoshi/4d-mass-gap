from fractions import Fraction as F
from random import Random
rng=Random(37022)
def add(*a):return tuple(map(sum,zip(*a)))
def neg(x):return tuple(-v for v in x)
def sub(x,y):return add(x,neg(y))
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def comm(x,y):return sub(mul(x,y),mul(y,x))
def vec():return (0,*(rng.randint(-5,5) for _ in range(3)))
def hess(b):
 return add(*(mul(x,x) for x in b),*(mul(x,y) for i,x in enumerate(b) for y in b[i+1:] for _ in range(2)))
for _ in range(500):
 x,y,z,w=[vec() for _ in range(4)]
 P=(F(1,2),)*4
 t=mul(mul(P,x),(F(1,2),)+(-F(1,2),)*3)
 a=[x,y,z,w,t]
 b=[sub(p,q) for p,q in zip(a,a[1:])]
 H=hess(b)
 assert H==add(mul(add(*b),add(*b)),*(comm(p,q) for i,p in enumerate(b) for q in b[i+1:]))
 J=sub(H,add(*(comm(p,q) for p,q in zip(a,a[1:]))))
 assert mul(J,P)[0]==0
i,j,k=(0,1,0,0),(0,0,1,0),(0,0,0,1)
assert mul(hess([i,j,neg(i),neg(j)]),k)[0]==-4
print('500 exact quaternion identities and twisted trace cancellations. Closed-loop ordered Hessian at k = -4.')
for _ in range(500):
 s=F(rng.randrange(1,50),100); B=F(rng.randrange(100),10)
 n=1
 while s*n*(n+1)<2*B:n+=1
 assert all(s*n+2*B/n<=s*m+2*B/m for m in range(1,101))
print('500 integer optima against 100 trial widths each.')
for N in range(2,302):
 a=F(1,5*N+3); t=F(1,5); n=t//a
 r=1;s=F(1,10);b=F(1,500)
 assert 5*n*a<=1 and (r+s*t)*t+4*b<=F(16,15)*t and r+s*n*a+2*b/(a*n)<=F(16,15)
print('300 exact surrogate windows (not Wilson samples).')
