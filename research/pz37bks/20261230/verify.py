"""Numerical finite cross-checks only. A free covariance is not a Wilson sample."""
import numpy as np
from fractions import Fraction as Q
from itertools import product
def mul(p,q):
    a,b,c,d=p;w,x,y,z=q
    return a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w
units=[tuple(Q(i==j) for i in range(4)) for j in range(4)]
units+=list(product([Q(1,2),Q(-1,2)], repeat=4))
for x,y in product(units,repeat=2):
    u=[mul(e,x) for e in units[:4]]
    assert sum(mul(mul(y,w),w)[0] for w in u)==-2*y[0]
    assert sum(sum((a-b)**2 for a,b in zip(y,mul(w,w))) for w in u)>=4
for z in product(range(-2,3),repeat=4):
    q=[sum(a*b for a,b in zip(s,z)) for s in product([-1,1],repeat=4)]
    A=sum(x*x for x in z)
    assert sum(x**4 for x in q)==16*(3*A*A-2*sum(x**4 for x in z))
    assert 3*sum(map(abs,q))**2>=16**2*A
L=512
k=2*np.pi*np.arange(L)/L
tests=0
for mass in (.005,.02,.1,.5,1.,3.):
    f=mass**2+4-2*np.cos(k)[:,None]-2*np.cos(k)[None,:]
    c=np.fft.ifft2(1/f).real
    c/=c[0,0]
    for m in (1,2,3,4):
        for j in range(1,14):
            n=2*j*m
            d=2*m
            a=c[n,n]-2*c[n+d,n]+c[n+d,n+d]
            b=c[n,n]-2*c[n,n-d]+c[n-d,n-d]
            h=lambda i:c[d*i,0]-c[d*(i+1),0]
            assert 4*abs(c[2*n,0]-c[2*n,d])<=a+b+1e-11
            assert a<=2*h(j)+1e-11 and b<=2*h(j-1)+1e-11
            tests+=1
        for N in range(1,101):
            v=sum((N-i)*(2 if i else 1)*2*(c[2*i,0]-c[2*i,2*m]) for i in range(N))
            assert -1e-9<=v<=16*m*N+1e-9
def bad(t,s):return Q(int(t==0)+int(s==0),2)
assert 2*(bad(8,0)-bad(8,2))==1 and bad(4,4)==bad(6,4)==bad(2,4)==0
print("400 quaternion pairs, 625 sign-sum cases,",tests,"diagonal tests, 2400 variance tests and axial counterexample passed")
# Counterexample to the withdrawn R2 intermediate implication.
c=lambda j:int(j==0)
C=lambda i,j:int((i==0)==(j==0))
assert all(abs(C(i,j)-C(i+1,j))<=c(i)-c(i+1) and C(i,j)==C(j,i) for i,j in product(range(6),repeat=2))
q1=C(1,1)-2*C(2,1)+C(2,2)
q2=C(1,1)-2*C(1,0)+C(0,0)
assert q1+q2==2 and (c(0)+c(1)-c(2)-c(3))/2<1 and c(0)-c(2)==1
print('R2 counterexample reproduced')
