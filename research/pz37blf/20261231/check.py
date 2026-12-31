"""Exact small sign ensembles and L1 concentration tests. No Wilson expectations."""
from itertools import product
from fractions import Fraction as F
from math import isqrt
for n in range(1,6):
 signs=list(product([-1,1],repeat=n))
 worst=F(1)
 count=0
 for x in product(range(5),repeat=n):
  s=sum(a*a for a in x)
  if not s: continue
  v=[abs(sum(a*b for a,b in zip(x,e))) for e in signs]
  m=F(sum(v),len(v))
  assert sum(z**3 for z in v)<=2*s*sum(v)
  assert 2*m*m>=s
  worst=min(worst,m*m/s)
  count+=1
 print('dimension',n,'coefficient vectors',count,'min squared factor',worst)
for n in range(2,8):
 signs=list(product([-1,1],repeat=n))
 M=[[((i+3)*(j+2)%11)-5 for j in range(n)] for i in range(n)]
 diag=sum(M[i][i] for i in range(n))
 c2=diag**2+sum((M[i][j]+M[j][i])**2 for i in range(n) for j in range(i))
 z=[sum(e[i]*e[j]*M[i][j] for i in range(n) for j in range(n)) for e in signs]
 assert sum(t*t for t in z)==len(z)*c2
 assert sum(map(abs,z))**2<=len(z)**2*c2
 print('matrix size',n,'second moment',c2)
for n in (2,16,128,1024):
 # A periodic velocity with plateaus +/-1 and two linear ramps of length 1/(2n).
 p=F(1,n)
 A=1-p/2
 B=p*(4*n)
 E2=p*(4*n)**2
 assert B==4 and E2==16*n
 print('ramp n',n,'A',A,'B',B,'EZ2',E2,'q',A*A/B)
