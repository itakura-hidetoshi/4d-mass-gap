"""Exact finite checks of sign orthogonality, selection and support. Not Wilson integrals."""
from itertools import product,combinations
from fractions import Fraction as F

for n in range(1,8):
 eps=list(product((-1,1),repeat=n))
 words=[()]+list(combinations(range(n),2))
 chars=lambda e:[1]+[e[i]*e[j] for i,j in words[1:]]
 W=[chars(e) for e in eps]
 assert all(sum(v[i]*v[j] for v in W)==len(W)*(i==j) for i in range(len(words)) for j in range(len(words)))
 x=list(range(1,n+1))
 vals=[abs(sum(a*b for a,b in zip(e,x))) for e in eps]
 assert 2*sum(vals)**2>=len(eps)**2*sum(v*v for v in x)
 assert sum(v**3 for v in vals)<=2*sum(v*v for v in x)*sum(vals)
 print(n,len(eps),len(words),'orthogonal')
# Pairwise zero sign-average alone is insufficient.
assert set(e[0]*e[1] for e in product((-1,1),repeat=2))=={-1,1}
for N in (12,16,32,64,128):
 d=N//2
 g={(4,0,0),(0,4,0),(0,0,4)}|set(product(range(24,4*d,4),range(0,4*d,4),range(0,4*d,4)))
 fixed={(0,0,1),(9,9,9),(12,12,12)}
 z={(a,b,c+2) for a,b,c in g}
 assert not z&g
 assert all(max(q)<=2*N for q in z)
 for p in z|g:
  for j in range(3):
   u=list(p);u[j]+=1
   assert tuple(u) not in z and tuple(u) not in g
 assert all(sum(abs(a-b) for a,b in zip(f,p))>=3 for f in fixed for p in z)
 assert not fixed&g
 assert all(sum(abs(a-b) for a,b in zip(f,p))>=3 for f in fixed for p in g)
 times=range(0,2*N,8)
 assert all(abs(i-j)>4 for i,j in combinations(times,2))
 print('N',N,'fields',len(times),'shifts',len(g),'triples',len(times)*len(g))
# Symmetric two-level response with one vanishing signal.
for n in range(2,9):
 eps=list(product((-1,1),repeat=n))
 A=[abs(sum(e)) for e in eps]
 B=[sum(e)**2 for e in eps]
 assert all(a==0 for a,b in zip(A,B) if b==0)
 assert max(F(a*a,b) for a,b in zip(A,B) if b)>0
