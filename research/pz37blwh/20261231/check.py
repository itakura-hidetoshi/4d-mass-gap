from fractions import Fraction as F
from math import ceil,sqrt
from random import Random
rng=Random(371)
for i in range(1,1001):
 a=F(1,i); b=F(rng.randrange(1,1000),10); H=F(rng.randrange(1,100000))
 N=ceil(sqrt(float(max(60*H,960*b/a,1200*a*b))))+1
 R=1+H/N**2; B=b/N**2; n=F(1,5)//a; S=16*n*B
 assert R<=F(61,60) and S<=n*a/60 and B*a<=F(1,1200)
 if i>=10:assert R+S+2*B/n<=F(16,15)
 if i>=4:assert 1-2*a*R>36*a*B
print('1000 rational checks of scale, budget and obstruction.')
for i in range(2,502):
 a=F(1,i);rho=1-a
 # Gaussian pair with variance 1 and covariance rho, constant derivative
 B=rho/(1-rho**2);J=1/(1-rho**2)
 assert 2*a*(J+B)==2
 assert 2<=a*(1+1+4*B)
print('500 Gaussian two-time score checks (comparison model only).')
