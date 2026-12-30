from itertools import combinations,product
from math import pi,cos,sin,log
def step(x,k,v=1):return tuple(a+(v if j==k else 0) for j,a in enumerate(x))
def edge(n,r):return ((0,0,r,n),1)
def inc(e):
 x,k=e
 return {(y,*sorted([k,l])) for l in range(4) if l!=k for y in [x,step(x,l,-1)]}
def face(p):
 x,i,j=p
 return [((x,i),1),((step(x,i),j),1),((step(x,j),i),-1),((x,j),-1)]
def trace(p,u):return cos(sum(s*u.get(e,0) for e,s in face(p)))
for N,W in product([1,2,4,16,64],[6,7,12]):
 d={edge(n,r) for n in range(2*N) for r in range(W)}
 P=set.union(*(inc(e) for e in d))
 assert len(P)==8*N*W+2*N+W
 for theta in [.2,pi/2,2.8]:
  u={edge(2*i,1):pi for i in range(N)}
  v={edge(2*i,3):pi for i in range(N)}|{edge(0,5):theta}
  for a,act in [(u,12*N),(v,12*N+6*(1-cos(theta)))]:
   assert abs(sum(1-trace(p,a) for p in P)-act)<1e-9
   for i in range(N):
    hits=inc(edge(2*i,0))
    assert sum(trace(p,a) for p in hits)==(4 if a is u else 6)
    assert trace(((0,0,0,2*i),1,2),a)==(-1 if a is u else 1)
print("45 cases OK")
