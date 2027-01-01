"""BMJ rational checks of variational bounds. Finite examples only."""
from fractions import Fraction as Q
from itertools import product

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def mv(A,x):
    return tuple(dot(r,x) for r in A)
def add(x,y):
    return tuple(i+j for i,j in zip(x,y))
def sub(x,y):
    return tuple(i-j for i,j in zip(x,y))
def q(x):
    return dot(x,x)
def solve(A,b):
    (a,c),(d,e)=A
    assert c==d and a>0 and a*e>c*c
    return ((e*b[0]-c*b[1])/(a*e-c*c),(a*b[1]-c*b[0])/(a*e-c*c))
V=list(product(map(Q,range(-2,3)),repeat=2))
N=0
for a,b in product(map(Q,range(-2,3)),repeat=2):
    D=((a,Q(1)),(Q(-1),b))
    G=tuple(zip(*D))
    H=tuple(tuple(dot(x,y)+int(i==j) for j,y in enumerate(D)) for i,x in enumerate(D))
    for s in V:
        r=solve(H,s)
        p=dot(r,s)
        assert p==q(r)+q(mv(G,r))
        for y in V:
            w=mv(G,y)
            lo=2*dot(s,y)-q(y)-q(w)
            hi=q(sub(s,mv(D,w)))+q(w)
            assert lo<=p<=hi and hi-lo==q(sub(s,mv(H,y)))
            N+=1
print('two-sided brackets',N)
# full control strictly improves on scalar multiples of a Poisson lift
# D=diag(1,3), s=(1,1), prices=identity
p=Q(1,2)+Q(1,10)
lift=1+Q(1,9)
restricted=2*lift/(2+lift)
assert p==Q(3,5)<restricted==Q(5,7)
print('full, scalar',p,restricted)
cnt=0
for a,b,x,y in product([Q(i,4) for i in range(10)],repeat=4):
    u=(x,y)
    v=(a*x,b*y)
    f=add(u,v)
    ok=dot(f,(a*f[0],b*f[1]))<=q(f)
    assert ok==(q(v)+dot(v,(a*v[0],b*v[1]))<=q(u)+dot(u,v))
    if ok:
        assert q(v)<=q(u) and q(f)<=2*dot(f,u)
    cnt+=1
print('inverse observation',cnt)
for m in (4,8,16,32,64):
    a=Q(1,m)
    rho=1-a
    var=1-rho*rho
    t=100/a
    n=2*m
    S=rho*rho/var
    P=S
    for j in range(2,n+1):
        A=P+1/t
        P=rho*rho*A/(1+var*A)
    assert 30*P<=1
    print('Gaussian m, value',m,float(P))

# D=(1,1); all inputs of the minimum norm lift lie along (1,1).
def price(x,y):
    return (1-x-y)**2+x*x+9*y*y
assert price(Q(9,19),Q(1,19))==Q(9,19)<price(Q(1,7),Q(1,7))==Q(5,7)
print('full, restricted lift',Q(9,19),Q(5,7))
