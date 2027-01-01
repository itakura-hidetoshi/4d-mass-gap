from fractions import Fraction as F
from random import Random
r=Random(37)
def q():
    return F(r.randrange(1,19),r.randrange(1,15))
def mul(a,b):
    w,x,y,z=a
    t,u,v,h=b
    return (w*t-x*u-y*v-z*h,w*u+x*t+y*h-z*v,w*v-x*h+y*t+z*u,w*h+x*v-y*u+z*t)
def su():
    a,b,c=[r.randrange(-8,9) for _ in range(3)]
    t=a*a+b*b+c*c
    return tuple(F(x,1+t) for x in [1-t,2*a,2*b,2*c])
def neg(x):
    return tuple(-z for z in x)
for _ in range(1024):
    x,y=su(),su()
    assert mul(neg(x),neg(y))==mul(x,y)
    vals=[(u[0],v[0],mul(u,v)[0]) for u in (x,neg(x)) for v in (y,neg(y))]
    assert all(sum(t[i]*t[j] for t in vals)==0 for i in range(3) for j in range(i))
print("1024 rational SU(2) center orbits, all 3 cross terms zero")
for j in range(1,201):
    a=F(1,j)
    l=1-a/2
    for e in [-a/16,a/16]:
        D=l+e
        E=D**2+a*a/256
        b=(a*F(5,4)*(1-D)-(1-2*D+E)-a*a/4)/(a*a)
        assert E-2*l*D+l*l==a*a/128 and b>F(1,10)
print("400 correlation boundaries passed")
for _ in range(300):
    n=r.randrange(2,18)
    l=1-F(1,r.randrange(2,30))
    d=[l**(-2*i-2)-l**(-2*i) for i in range(n)]
    e=[q() for i in d]
    s=[1/u+v for u,v in zip(d,e)]
    loss=sum(u*u*v/(1+u*v) for u,v in zip(d,e))
    assert sum(1/z for z in s)==l**(-2*n)-1-loss
    fees=[q() for _ in range(n)]
    h=[0]*n
    h[-1]=s[-1]
    for i in reversed(range(n-1)):
        c=fees[i]+h[i+1]
        h[i]=s[i]*c/(s[i]+c)
    alpha=[F(1)]
    for i in range(n-1):
        alpha.append(alpha[-1]*s[i]/(s[i]+fees[i]+h[i+1]))
    alpha.append(0)
    def price(a):
        return sum(s[i]*(a[i]-a[i+1])**2+fees[i]*a[i+1]**2 for i in range(n))
    assert price(alpha)==h[0]
    alt=[1]+[q() for i in range(n-1)]+[0]
    diff=sum((s[i]+fees[i]+h[i+1])*(alt[i+1]-s[i]*alt[i]/(s[i]+fees[i]+h[i+1]))**2 for i in range(n-1))
    assert price(alt)-h[0]==diff
print("300 exact deficit and penalized Bellman identities passed")
for _ in range(200):
    u,v,s,t,a,b=[q() for j in range(6)]
    g=1+u*u/a+v*v/b
    x,y=-s*u/(a*g),-s*v/(b*g)
    def cost(i,j):
        return (s+u*i+v*j)**2+a*i*i+b*j*j
    assert cost(x,y)==s*s/g
    assert cost(x+t,y-s)-cost(x,y)==(u*t-v*s)**2+a*t*t+b*s*s
print("200 two-coordinate weighted resolvent comparisons passed")
for _ in range(150):
    l=[F(r.randrange(1,10),10) for j in range(4)]
    w=[q() for j in l]
    w=[x/sum(w) for x in w]
    n=r.randrange(1,9)
    z=[x**n for x in l]
    g=[x/(1-x*x) for x in z]
    m=sum(a*b*c for a,b,c in zip(w,z,g))
    norm=lambda i:sum(a*b**2*c**(2*i) for a,b,c in zip(w,g,l))
    assert sum(norm(i)-norm(i+1) for i in range(n))==m
    slow=sum(a*b*b for a,b in zip(w,z))
    part=sum(a*sum(b**(2*j) for j in range(1,7)) for a,b in zip(w,z))
    assert part<=m and slow/(1-slow)<=m
print("150 terminal tests and spectral partial sum bounds passed")
