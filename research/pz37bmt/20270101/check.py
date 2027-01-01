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
    ideal=x**n-1
    assert ideal>52
    # Nonuniform residual profile. Remove exactly 3 units of resistance.
    delta=[(x-1)*x**i for i in range(n)]
    m=sum((1+i%2)*t for i,t in enumerate(delta))
    d=[t*(1-3*(1+i%2)/m) for i,t in enumerate(delta)]
    R=sum(d)
    assert min(d)>0 and R==ideal-3 and R>=49
    alpha=[F(1)]
    for t in d:alpha.append(alpha[-1]-t/R)
    P=sum((alpha[i]-alpha[i+1])**2/d[i] for i in range(n))
    W=sum(a*y*y/400 for y in alpha[1:])
    assert alpha[-1]==0 and P==1/R and W<=F(1,100) and P+W<=F(1,30)
    print('L, R, score, velocity, total',L,*[round(float(v),8) for v in (R,P,W,P+W)])
# A normalized observation with exact target mean and no in-band mass.
for L in (2,5,16,64):
    a=F(1,L)
    lam=1-a/2
    for m in (1,3,12,48):
        t=[1-a/10,1-9*a/10]
        y=[sum((v/lam)**j for j in range(m)) for v in t]
        N=sum(v*v for v in y)
        edge=sum((lam*((v/lam)**m-1))**2 for v in t)
        assert edge==sum((v-lam)**2*w*w for v,w in zip(t,y))
        assert 256*edge>a*a*N
print('16 off-band window counterexamples passed')
