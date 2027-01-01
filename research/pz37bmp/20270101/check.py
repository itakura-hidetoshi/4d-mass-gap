from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(37016)
def quat():
    x=[Q(rng.randrange(-4,5),3) for _ in range(3)]
    s=sum(t*t for t in x)
    return ((1-s)/(1+s), *(2*t/(1+s) for t in x))
def mul(p,q):
    a,b,c,d=p
    u,v,w,x=q
    return (a*u-b*v-c*w-d*x,a*v+b*u+c*x-d*w,a*w-b*x+c*u+d*v,a*x+b*w-c*v+d*u)
def sq(p): return sum(x*x for x in p)
for _ in range(1024):
    A,B=quat(),quat()
    x,y,z=A[0],B[0],mul(A,B)[0]
    d=sq([a-b for a,b in zip(mul(A,B),mul(B,A))])/4
    assert d==(1-x*x)*(1-y*y)-(x*y-z)**2
    assert 1-d<=2*(x*x+y*y+z*z)
    assert mul(tuple(-a for a in A),B)[0]==-z
    v=A[1:]
    assert sum(sq(v)-a*a for a in v)==2*sq(v)
print("1024 rational SU(2) commutators, center and tangent tests passed")
hits=[]
for h in [1,2,3,4,6,8,10,16,20,32]:
    a=Q(1,h)
    for j in range(1,13):
        gamma=Q(1,2**(j+3))
        delta=gamma/4
        x=[gamma,Q(3,2),Q(2*h)]
        w=[1-Q(1,32)-Q(1,128*h),Q(1,32),Q(1,128*h)]
        def m(k): return sum(p*t**k for p,t in zip(w,x))
        def advance(): return [p*(1-a*t/2)**2 for p,t in zip(w,x)]
        assert m(0)==1 and m(1)<=Q(1,8)
        for r in range(10000):
            C,M,Y=m(0),m(1),m(2)
            assert C>=Q(1,2)+4*M
            D,E=C-a*M,C-2*a*M+a*a*Y
            b=(1+delta)*M-Y-delta*C
            assert a*a*b==(2-a*(1+delta))*D-(1-a)*(1-a*delta)*C-E
            if b>gamma/8:
                hits.append(r)
                break
            w=advance()
            assert a*M<=4*(M-m(1)) and a*gamma<=8*(M-m(1))
        else: raise RuntimeError("no detection")
        for i in range(2*h): w=advance()
        assert m(0)>=Q(1,2)
        assert sum(p*(1+t)**2*(1-t) for p,t in zip(w,x))>0
print("120 spectra, first hit range",min(hits),max(hits),"post-filter mass passed")
for n in range(1,121):
    s=[Q(rng.randrange(1,500),rng.randrange(1,9)) for _ in range(n)]
    R=sum(1/t for t in s)
    w=[1/(t*R) for t in s]
    assert sum(w)==1 and sum(p*p*t for p,t in zip(w,s))==1/R
    assert 1/R<=sum(s)/(n*n)
    v=[Q(1,n)]*n
    assert sum(t*p*p for t,p in zip(s,v))-1/R==sum(t*(p-q)**2 for t,p,q in zip(s,v,w))
print("120 exact weighted score minima passed")
for h in range(2,502):
    a=Q(1,h)
    beta=2
    s=(1-a)**2/(2*a-a*a)
    F=(1+2*s)/(7+54*beta)
    U=3*F
    assert F==1-2*U-16*beta*U+2*(s-beta*U)
print("500 gauge obstruction boundaries passed")
for k in range(1,151):
    a=Q(1,k)
    assert Q(1,4)**2<= (1-a/4)**(4*k)
    assert Q(1,8)-Q(1,4)*Q(5,128)-Q(5,128)**2>Q(1,10)
print("150 tuned mode and approximation margins passed")
