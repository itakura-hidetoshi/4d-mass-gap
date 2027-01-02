"""Exact mesh, synthetic reversible finite-state transfer, beta=0 Haar.
Large powers enclosed by outward rounding to multiples of 2^-128.
"""
from fractions import Fraction as F
import json
def mesh(n):
    a=F(4,n)
    r=(1-a/2)**2
    x=F(1)
    cost=F(0)
    for _ in range(n):
        z=x/r
        cost+=(z-x)**2
        x=z
    assert cost==(1-r)*(x*x-1)/(1+r)
    if n>=188: assert cost<38
    assert n*(a/40)**2*F(2,3)/a==F(1,600)
    assert n*(a/40)**2/a==F(1,400)
    assert n*n*(a/40)**2==F(1,100)
    return dict(n=n,mesh=float(cost),haar_speed=str(n*(a/40)**2*F(1,3)/a))
scale=2**128
def enclose(x,k):
    assert 0<=x<=1 and k>=0
    if k==0:return F(1),F(1)
    lo,hi=enclose(x,k//2)
    y=x if k%2 else 1
    return F(int(lo*lo*y*scale),scale), F(-int(-(hi*hi*y*scale)//1),scale)
def cosine(t,lam,M):
    # Interval-enclosed short polynomial via exact fixed-point recurrence.
    c=1-(t-lam)**2/2
    assert c>=0
    # Round only the point approximation. For additive errors <=1/scale
    # the Chebyshev-U propagator is <= j+1, total error <= M*M/scale.
    u=scale; v=int(c*scale)
    s=u
    for _ in range(1,M):
        s+=v
        u,v=v,(2*c*v-u).__floor__()
    return F(s,M*scale)-F(M*M,scale),F(s,M*scale)+F(M*M,scale)
def model(n,good):
    # Product of two independent, symmetric binary transitions.
    # Both coordinates are centered orthonormal characters.
    a=F(4,n); lam=1-a/2; N=256*n*n
    eig=[lam-a/128 if good else F(0), F(1,4)]
    w=[F(9,16),F(7,16)]
    intervals=[enclose(1-(t-lam)**2/4,N) for t in eig]
    low=sum(p*l for p,(l,h) in zip(w,intervals))
    high=sum(p*h for p,(l,h) in zip(w,intervals))
    out=dict(n=n,N=N,good=good,finite_test=[float(low),float(high)])
    M=16*n
    cs=[cosine(t,lam,M) for t in eig]
    cl=sum(p*l for p,(l,h) in zip(w,cs))
    ch=sum(p*h for p,(l,h) in zip(w,cs))
    out.update(degree=2*(M-1),short_test=[float(cl),float(ch)])
    if good: assert M*a*cl>=32
    else: assert M*a*max(abs(cl),abs(ch))<32
    if not good:
        assert N*a*a*high**2<1024 and min(abs(t-lam) for t in eig)>a/16
        return out
    assert N*a*a*low**2>=1024
    normlo=sum(p*l*l for p,(l,h) in zip(w,intervals))
    normhi=sum(p*h*h for p,(l,h) in zip(w,intervals))
    def avg(val):
        assert min(val)>=0
        return (sum(p*l*l*x for p,(l,h),x in zip(w,intervals,val))/normhi,
                sum(p*h*h*x for p,(l,h),x in zip(w,intervals,val))/normlo)
    coef=[]
    for t in eig:
        z=1/(1+t)
        assert (1-t*t)*z==1-t
        g=F(0)
        for _ in range(n): g=t*g+(1-t*t)*z/20
        assert g==(1-t**n)/20
        coef.append(g)
    assert avg([(t-lam)**2 for t in eig])[1]<=(a/16)**2
    resp=avg(coef)
    inf=avg([x*x for x in coef])
    m=avg([(1-t)/(1+t) for t in eig])
    assert resp[0]>=F(3,80) and inf[0]>=F(9,6400) and inf[1]<=F(1,200)
    assert m[1]<=9*a/16 and inf[1]<=n*m[0]/400
    assert avg([t**n for t in eig])[0]>=F(1,64)
    out.update(response_lower=float(resp[0]),endpoint_upper=float(inf[1]),
               path_upper=float(n*m[1]/400),mesh_upper=float(38*m[1]))
    return out
ns=[188,256,512]
print(json.dumps(dict(mesh=[mesh(n) for n in [128]+ns],binary_product=[model(n,g) for n in ns for g in [True,False]]),indent=2))
