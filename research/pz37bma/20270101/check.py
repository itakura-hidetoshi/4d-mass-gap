from fractions import Fraction as F
from random import Random
from itertools import permutations,product
rng=Random(20270101)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sq(x):return dot(x,x)
def sub(x,y):return tuple(i-j for i,j in zip(x,y))
def vec():return tuple(F(rng.randrange(-10,11),7) for _ in range(3))
def mul(p,q):
 a,b,c,d=p
 e,f,g,h=q
 return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f
def unit():
 x=vec()
 r=sq(x)
 return ((1-r)/(1+r),*(2*i/(1+r) for i in x))
axes=[(0,*[int(j==i) for j in range(3)]) for i in range(3)]
rots=[]
for p in permutations(range(3)):
 sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
 for a,b in product([-1,1],repeat=2):
  rots.append((p,(a,b,a*b*sign)))
assert len(rots)==24
for _ in range(200):
 A=[vec() for i in range(3)]
 for i,j in product(range(3),repeat=2):
  assert sum(s[i]*s[j]*A[p[i]][p[j]] for p,s in rots)==(8*sum(A[k][k] for k in range(3)) if i==j else 0)
 x,y,z=A
 assert 4*sum(map(sq,A))-2*(dot(x,y)+dot(y,z)+dot(z,x))==2*sum(map(sq,A))+sq(sub(x,y))+sq(sub(y,z))+sq(sub(z,x))
 P=unit()
 assert sum(mul(mul(e,P),e)[0] for e in axes)==-3*P[0]
 L=vec()
 m=sum(map(sq,[x,y,z,L]))
 h=P[0]*m+2*mul(mul((0,*x),P),(0,*y))[0]
 assert (h-sq(sub(x,y))-sq(z)-sq(L))**2<=4*sq(sub(P,(1,0,0,0)))*m*m
print('200 exact color, corner, quaternion trace and defect cases passed')
for n in range(1,161):
 w=[F(n-j,n)**2 for j in range(n+1)]
 W=2*sum(w)-1
 assert W==F(2*n*n+1,3*n)
 g=[F(rng.randrange(-30,31),10) for j in range(n+1)]
 e=[F(rng.randrange(-10,11),10) for j in range(n+1)]
 P=F(3,7)
 h=[P+g[j]-g[j+1]+e[j] for j in range(n)]
 S=2*dot(h,w)-h[0]
 assert abs(S-W*P)<=4*max(map(abs,g))+(W+2)*max(map(abs,e))
 a=F(1,n+10)
 beta=F(n,5)
 R=(2/a-1)/(1+10*beta)
 B=beta*R/2
 assert a*(1+R+16*B+4*B)==2
print('160 exact signed sums, taper weights and gradient thresholds passed')
# Gaussian two-mode reversible example, equal masses. Square of projected norm strictly exceeds squared correlation.
for i in range(1,81):
 x,y=F(i,81),F(i,83)
 r=(x*x+y*y)/2
 z=(x**4+y**4)/(2*r)
 assert ((x+y)/2)**2<r<=z<=1
 assert r/(1-z)>=r/(1-r)
print('80 two-mode endpoint comparisons passed')
for n in range(1,101):
 t=1-F(1,n*n)
 w=[F(n-j,n)**2 for j in range(n+1)]
 g=[-t**j*n*n for j in range(n+1)]
 W=2*sum(w)-1
 S=2*sum(w[j]*(1-t**j) for j in range(n))
 assert S==W+g[0]+g[1]-2*sum((w[j]-w[j+1])*g[j+1] for j in range(n))
 assert 0<=S<=1
print('100 fixed-mode cancellation examples passed')
