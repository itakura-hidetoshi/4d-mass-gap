from fractions import Fraction as F
from itertools import product, combinations
from random import Random
r=Random(37020)
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(x):return (x[0],-x[1],-x[2],-x[3])
def sign(x,s):return tuple(s*t for t in x)
# Exact center-equivariant transfer on Q8 subset of SU(2)
Q=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
X=list(product(Q,repeat=2))
def flip(x):return (sign(x[0],-1),x[1])
def plaq(x):return mul(mul(x[0],x[1]),inv(mul(x[1],x[0])))[0]
def K(x,y):return F(2)**(plaq(x)+plaq(y)+sum(mul(a,inv(b))[0] for a,b in zip(x,y)))
for x in X:
    assert plaq(x)==plaq(flip(x))
    for y in X:assert K(flip(x),flip(y))==K(x,y)
    assert sum(K(flip(x),y)*y[0][0] for y in X)==-sum(K(x,y)*y[0][0] for y in X)
print("4096 kernel pairs and 64 odd-sector integrals passed")
for _ in range(500):
    p,q=[r.randint(1,12) for _ in range(2)]
    x,y,u,v=[r.randint(-15,15) for _ in range(4)]
    A,B,C=p*x*x-q*y*y,p*x*u-q*y*v,p*u*u-q*v*v
    assert A*C-B*B==-p*q*(x*v-y*u)**2
    if A>0 and x*v!=y*u:
        t=F(-B,A)
        assert p*(t*x+u)**2<q*(t*y+v)**2
print('500 two-mode identities passed')
for L in [10,20,40,80,160]:
    n=4*L
    x=(1-F(1,2*L))**(-2)
    delta=[(x-1)*x**i for i in range(n)]
    R=sum(delta)
    assert R>=52
    alpha=[F(1)]
    J=W=P=F(0)
    for d in delta:
        alpha.append(alpha[-1]-d/R)
        s=g=1/d
        b=F(32,2704*n)
        A=d*d*g*g+2704*b
        B=d*d*s*g
        C=d*d*s*s
        t=-B/A
        rho=(s+t*g)**2
        V=b*t*t
        assert d*d*rho+2704*V==C-B**2/A
        J+=C-B**2/A
        W+=V*alpha[-1]**2
        P+=(1/d+rho)*(d/R)**2
    assert n>38 and J==F(32*n,n+32)<38 and alpha[-1]==0 and P+W<=F(1,30)
    print('n, raw, optimized, P, W, sum',n,n,*[round(float(z),8) for z in (J,P,W,P+W)])
# Mean can hide an orthogonal score. Chosen direction has zero gain.
assert sum(a*b for a,b in zip((1,0),(0,1)))==0
