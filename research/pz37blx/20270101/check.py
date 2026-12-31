from fractions import Fraction as F
from random import Random
from math import ceil
import numpy as np
rng=Random(37024)
for _ in range(600):
    J=F(rng.randint(1,5000),1)
    C=F(rng.randint(0,1000),1001)*(J-1)
    D=2*J-1
    x,y,z=[F(rng.randint(-20,20),7) for _ in range(3)]
    def edge(D,C,x,y):return D*(x*x+y*y)/2-2*C*x*y
    U,V=D-2*C*C/D,C*C/D
    assert edge(D,C,x,z)+edge(D,C,z,y)==edge(U,V,x,y)+D*(z-C*(x+y)/D)**2
    assert U**2-4*V**2==D**2-4*C**2
print("600 exact rational elimination and invariant checks.")
for n in (1,2,4,8,16,32):
 for q in (0,.2,.5,.8,.95,.99):
    J=1/(1-q*q);D=2*J-1;C=q*J
    A=D*np.eye(2*n-1)-C*(np.eye(2*n-1,k=-1)+np.eye(2*n-1,k=1))
    e=np.eye(2*n-1)[n-1]
    b=np.linalg.solve(A,e)
    u,v=D,C
    for i in range(n.bit_length()-1): u,v=u-2*v*v/u,v*v/u
    assert abs(1/b[n-1]-u)<1.e-10
    assert abs(u-(1+q**(2*n))/(1-q**(2*n)))<1.e-10
print("36 constrained matrix solves vs elimination and reversible Gaussian formula.")
for N in range(2,502):
 q=F(N-1,N); J=1/(1-q*q); C=J*q; D=2*J-1
 n=1
 while n<D:n*=2
 assert n<=2*D
 assert 31*q**(8*n)<=1
print("500 exact Gaussian window checks. Comparison models only.")
