from fractions import Fraction as F
from random import Random
from math import exp,cos,sin,pi
from scipy.integrate import quad
rng=Random(20270101)
for i in range(1,1001):
 r=F(rng.randrange(1000),1000);R=1-r*r
 U=R*F(rng.randrange(33),1024);V=R*F(rng.randrange(33),1024)
 A=(R+U)/(1+r)**2;B=(R+V)/(1-r)**2
 J=(A+B+2)/4;C=(B-A)/4
 E=(1+r*r)*J-1-2*r*C
 assert U+V==4*E and ((2*J-1)**2-4*C*C)*R**2==(R+U)*(R+V)
 assert 4*R**2*J==4*R+(1-r)**2*U+(1+r)**2*V
 assert J*R<=F(17,16) and J*E<=F(61,3600)
 a=F(1,i+1)
 assert 31*a*(1-(1-a)**2)<450*(a/2)**2
print("1000 rational parity, time-scale and two-mode checks passed")
for b in [4,6,10,20,50,100,500,1000]:
 def I(f):return quad(lambda t:f(cos(t))*exp(b*(cos(t)-1))*sin(t)**2,0,pi,epsabs=1e-14,epsrel=1e-12)[0]
 Z=I(lambda z:1)
 r=I(lambda z:z)/Z
 J=1+b*r/3;C=(b-r)/3
 A=I(lambda z:2*(1+z)*(1-b*(1-z)/3)**2)/Z-1
 B=I(lambda z:2*(1-z)*(1+b*(1+z)/3)**2)/Z-1
 assert abs(A-(2*J-1-2*C))<1e-8 and abs(B-(2*J-1+2*C))<1e-8
 assert A*B>=1.25 and b*(1-r)<=1.5
 print('beta=%d rho=%.10f Delta=%.8f'%(b,r,A*B))
# Two-point refresh chain. Algebraic moment identities for a reversible pair.
for n in range(2,202):
 p=F(1,n+1);r=F(n-1,n)
 pi=[p,1-p];f=[1-p,-p]
 E=lambda h:sum(pi[i]*((r if i==j else 0)+(1-r)*pi[j])*h(f[i],f[j]) for i in range(2) for j in range(2))
 assert E(lambda x,y:(x+y)*(x-y)**2)==2*(1-r)*E(lambda x,y:x**3)
 assert E(lambda x,y:(x-y)**2)==2*(1-r)*p*(1-p)
print('200 exact two-point moment checks. No differential score assumed.')
