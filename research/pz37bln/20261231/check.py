from fractions import Fraction as Q
from math import pi,sin,cos,exp,fsum
def u(x,n):
    p,q=1,2*x
    for j in range(n): p,q=q,2*x*q-p
    return p
for x in (Q(-1),Q(-2,3),Q(0),Q(1,5),Q(1)):
    for n in range(14):
        assert u(-x,n)==(-1)**n*u(x,n)
        for d in range(10):
            assert u(x,n)*u(x,d+n)==sum(u(x,d+2*j) for j in range(n+1))
print("fusion 700 and center 70: exact OK")
for t in (0.5,2,10,60,300):
    h=pi/16384
    angle=[(j+0.5)*h for j in range(16384)]
    weight=[exp(t*(cos(a)-1))*sin(a)**2 for a in angle]
    vals=[fsum(w*sin((k+1)*a)/((k+1)*sin(a)) for a,w in zip(angle,weight))/fsum(weight) for k in range(9)]
    r=2*t/(2*t+3)
    assert all(-1e-12<=b<=r*a+1e-12 for a,b in zip(vals,vals[1:]))
    print("t, fundamental, upper",t,round(vals[1],10),round(r,10))
for x in (Q(1,100),Q(1,10),Q(6,25)):
    assert sum((n+1)**2*x**n for n in range(1,129))<=4*x/(1-4*x)
print("dimension series OK")
