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
def sample():
    a,b,c=[r.randint(-5,5) for _ in range(3)]
    t=a*a+b*b+c*c
    x=tuple(F(v,1+t) for v in (1-t,2*a,2*b,2*c))
    assert mul(x,inv(x))==(1,0,0,0)
    return x
def step(x,i):
    return tuple((u+(j==i))%L for j,u in enumerate(x))
def face(U,x,i,j):
    return mul(mul(U[x,i],U[step(x,i),j]),inv(mul(U[x,j],U[step(x,j),i])))
def loop(U,i):
    x=(0,)*4
    g=(1,0,0,0)
    for _ in range(L):
        g=mul(g,U[x,i])
        x=step(x,i)
    return g
count=0
for L in (2,3,4):
    X=list(product(range(L),repeat=4))
    U={(x,i):sample() for x in X for i in range(4)}
    before={(x,i,j):face(U,x,i,j) for x in X for i,j in combinations(range(4),2)}
    for cut in range(4):
        V={(x,i):sign(g,-1 if i==cut and x[i]==L-1 else 1) for (x,i),g in U.items()}
        for p,v in before.items():
            assert face(V,*p)==v
            count+=1
        for i in range(4):
            assert loop(V,i)==sign(loop(U,i),(-1)**(cut==i))
        assert mul(loop(V,0),loop(V,1))==sign(mul(loop(U,0),loop(U,1)),(-1)**(cut in [0,1]))
print(count,'periodic SU(2) face checks, 48 single and 12 paired loop checks passed')
for L in (2,4,8,16,32,64):
    a=F(1,L)
    n=4*L
    x=(1-a/2)**(-2)
    R=x**n-1
    delta=[(x-1)*x**i for i in range(n)]
    rho=[8/(R*d) for d in delta]
    S=[1/d+p for d,p in zip(delta,rho)]
    B=[F(11,1000)]+[F(0)]*(n-1)
    J=sum(d*d*p for d,p in zip(delta,rho))
    loss=sum(d-1/s for d,s in zip(delta,S))
    assert loss>3 and max(B)>a/400 and J==8 and J+2704*sum(B)<=38
    alpha=[F(1)]
    for d in delta:alpha.append(alpha[-1]-d/R)
    P=sum(s*(alpha[i]-alpha[i+1])**2 for i,s in enumerate(S))
    W=sum(b*alpha[i+1]**2 for i,b in enumerate(B))
    assert alpha[-1]==0 and P==1/R+J/R**2 and W>F(1,100) and P+W<=F(1,30)
    print('L, loss, P, W, total',L,*[round(float(z),8) for z in (loss,P,W,P+W)])
# Two observations with a common off-band component
for L in (2,4,8,16,32,64):
    a=F(1,L)
    lam=1-a/2
    freq=[lam,1-a/10]
    f,g=[F(1),F(1)],[F(1),F(-1)]
    def form(x,y):return sum((256*(t-lam)**2-a*a)*u*v for t,u,v in zip(freq,x,y))
    A,B,C=form(f,f),form(f,g),form(g,g)
    assert A>0 and C>0 and A*C<B*B
    t=-B/A
    w=[t*u+v for u,v in zip(f,g)]
    assert form(w,w)<0 and sum(x*x for x in w)>0
print("6 two-observation tests passed")
# Coefficients scale a single field in both costs.
for _ in range(250):
    d,s,t=[F(r.randint(-10,10),7) for _ in range(3)]
    w=-d*s/(1+d*d)
    cost=lambda v:(s+d*v)**2+v*v
    assert cost(t)-cost(w)==(1+d*d)*(t-w)**2
print('250 single-field tests passed')
