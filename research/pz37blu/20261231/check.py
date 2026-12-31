"""BLU finite checks. Deterministic, standard library only."""
from math import sin,cos,exp,pi,sqrt,fsum,prod
from random import Random
from fractions import Fraction as Q
rng=Random(37)
def mul(a,b):
    w,x,y,z=a
    r,s,t,u=b
    return (w*r-x*s-y*t-z*u,w*s+x*r+y*u-z*t,w*t-x*u+y*r+z*s,w*u+x*t-y*s+z*r)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(c,a):return tuple(c*x for x in a)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def randomq():
    a=[rng.gauss(0,1) for _ in range(4)]
    return scale(1/sqrt(dot(a,a)),a)
def alg():return (0,)+randomq()[1:]
def adj(u,x):return mul(mul(u,x),inv(u))
def flow(x,s):
    a=sqrt(dot(x,x))
    return (cos(s*a),)+scale(sin(s*a)/a,x)[1:]
one=(1.,0.,0.,0.)
zero=(0.,0.,0.,0.)
error=0
for _ in range(300):
    T,g,h,X,Y=[randomq() for i in range(5)]
    v=alg()
    left=adj(inv(mul(mul(g,T),inv(h))),adj(g,v))
    right=adj(h,adj(inv(T),v))
    assert max(abs(a-b) for a,b in zip(left,right))<1e-13
    a,b=rng.random(),rng.random()
    def time(s):return dot(mul(flow(v,a*s),X),mul(flow(v,b*s),Y))
    dt=0.0003
    e=abs((time(dt)+time(-dt)-2*time(0))/dt**2+(a-b)**2*dot(v,v)*dot(X,Y))
    error=max(e,error)
    P=one
    vs=[]
    data=[]
    for sign in (1,1,-1,-1):
        x=randomq()
        w=alg()
        data.append((x,w,sign))
        if sign<0:P=mul(P,inv(x))
        vs.append(adj(P,scale(sign,w)))
        if sign>0:P=mul(P,x)
    def face(s):
        p=one
        for x,w,sign in data:
            y=mul(flow(w,s),x)
            p=mul(p,y if sign>0 else inv(y))
        return p[0]
    t=zero
    c=zero
    for w in vs:
        c=add(c,add(mul(t,w),scale(-1,mul(w,t))))
        t=add(t,w)
    H=mul(add(mul(t,t),c),P)[0]
    assert abs(H)<=4*sum(dot(w,w) for w in vs)+1e-12
    error=max(error,abs((face(dt)+face(-dt)-2*face(0))/dt**2-H))
assert error<3e-6
print('300 SU2 faces and temporal pairs, max second difference error',error)
for n in range(1,65):
    a=[1-Q(abs(j),n) for j in range(-n,n+1)]
    assert sum((x-y)**2 for x,y in zip(a,a[1:]))==Q(2,n)
    assert sum(x*x for x in a)==Q(2*n*n+1,3*n)
print('64 exact tent identities')
for _ in range(24):
    m=5
    k=[[Q(rng.randrange(1,16)) for j in range(m)] for i in range(m)]
    k=[[k[i][j]+k[j][i] for j in range(m)] for i in range(m)]
    eps=min(map(min,k))/max(map(max,k))
    v=[Q(1)]*m
    old=None
    for n in range(35):
        z=[dot(row,v) for row in k]
        w=[x/y for x,y in zip(z,v)]
        if old is not None:
            assert min(w)>=min(old) and max(w)<=max(old)
            assert max(w)-min(w)<=(1-eps)*(max(old)-min(old))
        old=w
        v=z
print('24 positive matrices, 34 exact ratio contractions each')
for b in [.2,1,3,8]:
    r=[]
    t=[]
    for j in range(2048):
        x=2*pi*j/2048
        v=1+.5*sin(x)
        dv=.5*cos(x)
        d=dv-b*v*sin(x)
        r.append(exp(b*cos(x))*(d*d-dv*dv-b*v*v*cos(x)))
        t.append(exp(b*cos(x)))
    assert abs(fsum(r)/fsum(t))<1e-11
print('4 weighted circle acceleration identities')
