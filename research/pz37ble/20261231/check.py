from itertools import product
from fractions import Fraction as F
import math
for N in [12,14,16,32,64,128]:
 d=N//2
 fixed={(0,0,1),(9,9,9),(12,12,12),(15,15,15),(18,18,18)}
 g={(4,0,0),(0,4,0),(0,0,4)}|{(4*i,4*j,4*k) for i,j,k in product(range(6,d),range(d),range(d))}
 assert len(g)==3+(d-6)*d*d and not g&fixed
 allpoints=g|fixed
 for x in g:
  assert max(x)+1<=2*N
  for i in range(3):
   for s in (-1,1):
    y=list(x);y[i]+=s
    assert tuple(y) not in allpoints
 print(N,len(g))
# Gram identity for equicorrelated samples with correlation r.
# Z = -sum G_i / C, a = 1, Gram(G)= (1-r)I + r11^T.
for m in [2,8,64,1024]:
 for r in [F(0), F(1,3), F(1)]:
  C=1+(m-1)*r
  z2=(m+m*(m-1)*r)/C**2
  assert C*z2==m
  print(m,r,C,z2)
