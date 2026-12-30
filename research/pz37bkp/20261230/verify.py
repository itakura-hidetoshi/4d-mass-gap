from itertools import product
from math import pi,cos,sin
def step(x,k,v=1):return tuple(a+(v if j==k else 0) for j,a in enumerate(x))
def edge(n,r):return ((0,0,r,n),1)
def inc(e):
 x,k=e
 return {(y,*sorted([k,l])) for l in range(4) if l!=k for y in [x,step(x,l,-1)]}
def face(p):
 x,i,j=p
 return [((x,i),1),((step(x,i),j),1),((step(x,j),i),-1),((x,j),-1)]
def trace(p,u):return cos(sum(s*u.get(e,0) for e,s in face(p)))
for N,W,a,t,g in product([1,2,4,16,64],[6,7,12],[.01,.1],[.2,.7],[.05,.5]):
 d={edge(n,r) for n in range(2*N) for r in range(W)}
 P=set.union(*(inc(e) for e in d))
 u={e:a for e in d};v={e:-a for e in d}
 for i in range(N):
  u[edge(2*i,1)]+=t
  v[edge(2*i,3)]-=t
 v[edge(0,5)]-=g
 adjacent={e for p in P for e,_ in face(p)}
 for z,k in d:
  m=(step(z,0,2),1)
  assert m not in adjacent
  u[m]=v[m]=(u[z,k]+v[z,k])/2
 for z,k in d:
  w=step(z,1)
  b=sum(u.get((step(z,0,j),0),0)-u.get((step(w,0,j),0),0) for j in range(2))+u[step(z,0,2),1]
  assert abs(2*b-u[z,k]-v[z,k])<1e-12
 hs={((0,0,0,2*i),2) for i in range(N)}
 assert len(set.union(*(inc(e) for e in hs)))==6*N
 assert all(inc(e)&P=={(e[0],1,2)} for e in hs)
 assert all(u[e]!=v[e] for e in d)
 assert all(trace(p,m)>0 for p in P for m in (u,v))
 q=3+int(W==6)
 assert abs(sum(trace(p,u)-trace(p,v) for p in P)-q*(cos(a)-cos(a+g))-(6-q)*(1-cos(g)))<1e-9
 for i in range(N):
  p=((0,0,0,2*i),1,2)
  assert abs(trace(p,v)-trace(p,u)-(1-cos(t)))<1e-10
print('120 cases passed')
