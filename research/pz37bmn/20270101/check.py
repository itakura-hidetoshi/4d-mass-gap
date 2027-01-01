from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(37014)
def draw(): return F(rng.randint(-20,20),11)
for _ in range(1024):
    u,v,w,x=map(lambda _:abs(draw())+1,range(4))
    a,b=draw(),draw()
    assert (u*a*w*b+u*a*x*(-b)+v*(-a)*w*b+v*(-a)*x*(-b))/((u+v)*(w+x)) == ((u-v)*a/(u+v))*((w-x)*b/(w+x))
print("1024 normalized product tests passed")
for n in range(1,81):
    a=[F(n-i,n) for i in range(n+1)]
    h=[draw() for _ in a]
    p=[draw() for _ in a]
    c=[abs(draw()) for _ in a]
    H=[h[0]]
    for i in range(n): H.append(H[-1]-p[i+1])
    J=sum(a[i]**2*h[i]-a[i+1]**2*h[i+1]+c[i]/n**2-a[i+1]**2*p[i+1] for i in range(n))
    A=sum((a[i]**2-a[i+1]**2)*H[i] for i in range(n))
    assert J==A+sum(c[:-1])/n**2
    assert sum(x*x for x in a[1:])==F((n-1)*(2*n-1),6*n)
    U=abs(draw())
    assert J+U*sum(x*x for x in a[1:])<=A+max(c)/n+U*n/3
print("80 signed prefix identities and taper costs passed")
for m in range(1,151):
    a=F(1,5*(m+1))
    c=sum(F(1,2)-a*j for j in range(1,m+1))/m
    assert c==F(2,5)
    assert 31*c*c-1==F(99,25)
print("150 early response and tariff boundary tests passed")
for i in range(3000):
    b,c,e,z,y,g=[draw() for _ in range(6)]
    c=z*g-e*y
    assert (30*b*e+y)**2+(30*b*z-g)**2+(c-b)**2+30*b*b*(1-30*(e*e+z*z))+(1-c*c-y*y)==g*g-(62*b*c-31*b*b-1)
print("3000 exact joint response square decompositions passed")
for i in range(1,501):
    beta=F(i,10)
    k=6*beta
    z=1/(4+k)
    v=3*z/(3+2*k)
    for t in [F(0),F(1,2),F(1)]:
        assert t*v+(1-t)*z>=3/((4+6*beta)*(3+12*beta))
print("1500 axial and transverse lower checks passed")
for a,beta in [(F(1,1000),1),(F(1,10000),3),(F(1,1000000),10)]:
    N=F(3,2*a*(4+6*beta)*(3+12*beta))
    print("necessary effective support at a, beta",a,beta,N,"ceiling",-(-N.numerator//N.denominator))
# A rational enclosure of exp(-4/5), using successive alternating sums.
from math import factorial
def approx(n): return sum(F(-4,5)**j/factorial(j) for j in range(n+1))
lo,hi=approx(15),approx(16)
k=lambda x:F(155,16)*(1-x)**2-F(4,5)
assert F(213762,100000)<k(hi)<k(lo)<F(213763,100000)
print("spectral fee constant enclosed in (2.13762,2.13763)")
# A spectral test with a negative T eigenvalue. This is not a Wilson measurement.
a=F(1,10)
delta,theta=F(1,4),F(3,4)
spec=[(F(1,2),F(1,4)),(F(2),F(1,2)),(F(20),F(1,4))]
S=lambda x:1-a*x/2
r=50
assert sum(w*(x-delta)*(theta-x)*S(x)**40 for x,w in spec)<0
br=sum(w*(x-delta)*(theta-x)*S(x)**(2*r) for x,w in spec)
assert 0<4*br/(theta-delta)**2<=F(1,4)
ell=400
m=[sum(w*x**j*S(x)**(2*ell) for x,w in spec) for j in range(5)]
assert 0<m[4]<=m[2]<=m[0]
assert sum(w*x**4*(1-a*x)**(2*ell) for x,w in spec)>1
print("lazy filter and independent polynomial band witness passed")
