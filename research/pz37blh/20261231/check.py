"""Finite graph verification only. No Wilson expectations are estimated."""
from math import isqrt
from itertools import product
for N in [24,32,64,128,256,512,1024]:
 m=3*(2*N)**2*(2*N+1)**2
 n=len(range(0,2*N,8))
 p=isqrt((m-1)//n)+1
 assert n*(p-1)**2<m<=n*p*p
 assert n*(1+p)<=m
 residual=m-n*(1+p)
 full,extra=divmod(residual,p)
 assert full+(extra>0)<=n*p
 assert n-1+n*p+residual==m-1
 assert all(abs(8*i-8*j)>=8 for i in range(n) for j in range(i))
 print(N,m,n,p,p+2,full,extra)
# Enumerate the two layers for a smaller graph; the physical tests above use integer arithmetic.
for m,n in [(64,4),(512,8),(8192,16)]:
 p=isqrt((m-1)//n)+1
 e=[{i} for i in range(m)]
 for i in range(1,m):
  j=i-1 if i<n else ((i-n)//p if i<n+n*p else n+(i-n-n*p)//p)
  e[i].add(j); e[j].add(i)
 A=set(range(n))
 for _ in range(2): A=set().union(*(e[j] for j in A))
 assert len(A)==m and max(map(len,e))<=p+3
 print('tree',n,m,'two-step cover',len(A))
