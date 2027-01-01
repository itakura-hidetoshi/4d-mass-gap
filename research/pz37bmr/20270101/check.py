from fractions import Fraction as F
from random import Random
r=Random(37018)
def q(): return F(r.randint(-10,10),r.randint(1,12))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,x): return [dot(a,x) for a in A]
def plus(x,y): return [a+b for a,b in zip(x,y)]
def scale(t,x): return [t*a for a in x]
for _ in range(200):
    m=r.randrange(1,11)
    z=[F(r.randrange(12),12) for j in range(4)]
    def c(i): return sum(x**(i+1) for x in z)/4
    I=sum(x/(1-x) for x in z)/4
    residual=sum(x**(2*m+1)/(1-x) for x in z)/4
    assert I-residual==sum(c(i) for i in range(2*m))
    assert sum(c(i+j)-c(i+j+1) for i in range(m) for j in range(m))==sum(c(i)-c(i+m) for i in range(m))
    A=[[q(),q()],[q(),q()]]
    H=[[int(i==j)+dot(A[i],A[j]) for j in range(2)] for i in range(2)]
    (a,b),(d,e)=H
    inv=[[e,-b],[-d,a]]
    t=[q(),q()]
    w=scale(-1/(a*e-b*d),mv(inv,t))
    assert mv(H,w)==scale(-1,t)
    v=[q(),q()]
    diff=plus(v,scale(-1,w))
    assert 2*dot(t,v)+dot(mv(H,v),v)-dot(t,w)==dot(mv(H,diff),diff)>=dot(diff,diff)
print('200 mixed spectra and 200 coupled coercive systems passed')
for L in (10,20,40,80,160):
    a=F(1,L)
    k=F(1,20)
    n=4*L
    z=(1-a/2)**(2*n)
    assert 5*k*n*a==1 and z/(1-z)<F(1,30)
    # Scalar model with an explicit charge on every intermediate velocity
    S=[(1-a/2)**(2*i+2)/(1-(1-a/2)**2) for i in range(n)]
    # linear interpolation in inverse resistance, computed in closed form
    x=(1-a/2)**2
    alpha=[(1-x**(n-i))/(1-z) for i in range(n+1)]
    P=sum(S[i]*(alpha[i]-alpha[i+1])**2 for i in range(n))
    W=sum(a*alpha[i+1]**2/400 for i in range(n))
    assert P==z/(1-z) and W<=F(1,100) and P+W<F(1,30)
    print(L,n,round(float(P),8),round(float(W),8))
