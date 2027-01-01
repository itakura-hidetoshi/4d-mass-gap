from fractions import Fraction as F
from random import Random
from math import log
r=Random(37019)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def tr(A): return list(zip(*A))
def mul(A,B): return [[dot(x,y) for y in tr(B)] for x in A]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def invneg(A):
    (a,b),(c,d)=A
    assert a>0 and b==c and a*d>b*c
    return [[x/(b*c-a*d) for x in row] for row in [[d,-b],[-c,a]]]
def rand(): return [[F(r.randint(-4,4),5) for j in range(2)] for i in range(2)]
def mv(A,x): return [dot(a,x) for a in A]
def sq(x): return dot(x,x)
def plus(x,y): return [a+b for a,b in zip(x,y)]
I=[[F(1),F(0)],[F(0),F(1)]]
for test in range(160):
    lam=[F(r.randint(-16,19),20) for j in range(6)]
    if sum(lam)<0: lam=[-v for v in lam]
    D=sum(lam)/len(lam)
    n=r.randrange(1,18)
    c=lambda i: sum(v**(2*i) for v in lam)/len(lam)
    for i in range(10):
        assert c(i+1)>=D**2*c(i)
        assert c((i+1)*n)>=D**(2*n)*c(i*n)
    floor=sum(v**(2*n)/(1-v**(2*n)) for v in lam)/len(lam)
    assert floor>=D**(2*n)*(1+floor)
    S=rand()
    Q=mul(tr(S),S)
    controls=[]
    for _ in range(6):
        A,D,P=rand(),rand(),rand()
        H=add(I,add(mul(tr(D),D),mul(mul(tr(P),Q),P)))
        B=mul(tr(D),A)
        K=mul(invneg(H),B)
        Q=add(mul(tr(A),A),mul(tr(B),K))
        assert Q==[list(row) for row in tr(Q)]
        controls.append((A,D,P,K))
    z=[F(1),F(-2)]
    value=dot(z,mv(Q,z))
    cost=0
    for A,D,P,K in reversed(controls):
        w=mv(K,z)
        cost+=sq(plus(mv(A,z),mv(D,w)))+sq(w)
        z=mv(P,w)
    assert cost+sq(mv(S,z))==value>=0
print("160 mixed spectral measures and 160 six-stage coupled policies: passed")
for L in [4,8,16,32,64,128]:
    a=F(1,L)
    n=4*L
    x=(1-a/2)**2
    d=[x**(-i-1)-x**(-i) for i in range(n)]
    R=sum(d)
    assert R>=49
    alpha=[F(1)]
    for h in d:alpha.append(alpha[-1]-h/R)
    assert alpha[-1]==0
    P=sum((alpha[i]-alpha[i+1])**2/d[i] for i in range(n))
    W=sum(a*y*y/400 for y in alpha[1:])
    assert P==1/R and W<=F(1,100) and P+W<=F(1,30)
    print(L,n,float(P+W))
print('necessary k bound',9/(40*log(31)))
