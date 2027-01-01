"""BMH. Exact rational checks. No simulation of Wilson tuning."""
from fractions import Fraction as Q
from itertools import product

def bridge(m):
    a=Q(1,m)
    n=2*m
    rho=1-a
    t=100/a
    var=1-rho*rho
    D=1+rho*rho+var/t
    u=[Q(0),Q(1)]
    for i in range(n-1):
        u.append((D*u[-1]-rho*u[-2])/rho)
    u=[x/u[-1] for x in reversed(u)]
    assert u[0]==1 and u[-1]==0 and all(0<x<1 for x in u[1:-1])
    w=[(rho**i-rho**(2*n-i))/(1-rho**(2*n)) for i in range(n+1)]
    def loss(z):
        return sum((rho*x-y)**2 for x,y in zip(z,z[1:]))/var
    def norm(z):
        return sum(x*x for x in z[1:-1])
    d=[x-y for x,y in zip(w,u)]
    assert loss(w)==rho**(2*n)/(1-rho**(2*n))
    assert loss(w)+norm(w)/t==loss(u)+norm(u)/t+loss(d)+norm(d)/t
    assert loss(u)<=loss(w)+norm(w)/t<=Q(1,30)
    assert 5*Q(1,10)*n*a==1
    assert 31*rho**(2*n)<=1
    assert rho**(2*n)-rho**(4*n)>=Q(29,62)*(1-2*a)**(2*n)
    return [float(x) for x in (loss(w),loss(u),u[m],rho**(2*n)-rho**(4*n))]
for m in [4,8,16,32,64,128]:
    print('m, Fisher, residual, midpoint, Gram',m,*bridge(m))

count=0
for m,n,j in product(range(3,25),range(1,42),range(-32,33)):
    lam=Q(j,32)
    d=(1-lam)*m/2
    b=(1-Q(2,m))**(2*n)
    x=lam**(2*n)
    assert x-x*x>=b*(1-x-d)
    count+=1
print('spectral inequalities',count)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def project(s,x):
    return [v*dot(s,x)/dot(x,x) for v in x]
def dist(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))
lines=[(Q(1),Q(i,3)) for i in range(-3,4)]
for s,x,y,z in product(lines,repeat=4):
    r=s
    for j,v in enumerate([x,y,z],1):
        r=project(r,v)
        assert dist(s,project(s,v))<=dist(s,r)<=j*(dot(s,s)-dot(r,r))
print('ordered projections',len(lines)**4)

hits=0
for m,weight,j in product(range(4,21),range(1,21),range(1,11)):
    a=Q(1,m)
    n=2*m
    p=Q(weight,21)
    l=1-a*Q(j,10)
    r=1-a*Q(20-j,10)
    if p*(1-l)+(1-p)*(1-r)>a:
        continue
    x,y=l**(2*n),r**(2*n)
    q=1-p*x-(1-p)*y
    if q<Q(30,31):
        continue
    gram=p*x*(1-x)+(1-p)*y*(1-y)
    assert gram>=q*(1-a/q)**(2*n)>=Q(30,31)*(1-Q(31,30)*a)**(2*n)
    hits+=1
assert hits
print('weighted Jensen cases',hits)
