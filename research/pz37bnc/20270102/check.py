"""Rational arithmetic for finite boxes and noncommuting projection products."""
from fractions import Fraction as F
import json
b=F(1,6912)
q=36*b
color=(102*b)**2/(1-q)/(1-228*b)
layer=96*q*q/(1-q)**3/(1-228*b)
assert color==F(289,1276644) and color<F(1,4096)
assert layer<F(1,256)
assert (1-F(1,64))-F(1,16)>F(1,512)
# A 3-dimensional test with two genuinely noncommuting orthogonal rank-one projections.
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def P(u,x):return tuple(a*dot(x,u)/dot(u,u) for a in u)
v=(F(1),F(0),F(0))
u=[(1,80,0),(1,40,70)]
assert P(u[0],P(u[1],v))!=P(u[1],P(u[0],v))
def run(n):
    a=F(4,n);theta=a/2;lam=1-theta
    y=v;g=(F(0),)*3
    total=0
    for i in range(n):
        h=u[i%2]
        p=P(h,v)
        assert dot(p,p)<=F(1,4096)
        def T(x):return tuple(lam*z+theta*w for z,w in zip(x,P(h,x)))
        y=T(y)
        g=tuple(z+(z1-z2)/8 for z,z1,z2 in zip(T(g),v,T(v)))
        total+=theta*(1-dot(p,p))/64
        assert all(t+8*s==x for t,s,x in zip(y,g,v))
    assert F(1,64)<=dot(v,y)
    assert F(3,32)<=dot(v,g)
    assert F(9,1024)<=dot(g,g)<=total<=F(1,32)
    old=theta*sum(lam**j for j in range(n))/n
    assert old<=theta
    return dict(n=n,gram=float(dot(v,y)),response=float(dot(v,g)),endpoint_information=float(dot(g,g)),path_information=float(total),single_color_unit_sum_response_ceiling=float(old))
def haar(n):
    # Haar, one normalized plaquette f=2 Re(U), E|grad_C f|^2=3.
    a=F(4,n); t=a/2; r=1-t
    z=F(0); w=F(0); x=F(1); cost=F(0)
    for _ in range(n):
        z=r*z+t*F(1,20)
        w=r*w+(1-r)*F(1,20)
        d=x/(r*r)-x
        x+=d
        cost+=d*d
    assert w==z==(1-r**n)/20 and z>=F(3,80)
    assert F(9,6400)<=z*z<=F(1,200)
    assert x*r**(2*n)==1
    if n>=188: assert cost<=38
    active=n*t/(1200*a)
    both=n*t*t/(1200*a)
    assert z*z<=6*a*active and active==1/(600*a)
    assert both==F(1,1200)<F(1,600)<F(38,10816)
    return dict(n=n,response=float(z),endpoint_info=float(z*z),mesh_cost=float(cost),active_only=str(active),both=str(both))
ns=(128,188,256,512)
print(json.dumps(dict(ratio=str(color),layer=str(layer),layer_upper=float(layer),noncommuting=[run(n) for n in ns],haar_exact_formula=[haar(n) for n in ns]),indent=2))
