"""Rational certificate for inequalities used in BNI. No simulated gauge data."""
from fractions import Fraction as Q
from math import factorial
import json

def kernel(u):
    return (1+u)/(1-u)**3-1

def exp_bound(x,n=20):
    z=sum(x**i/factorial(i) for i in range(n+1))
    return z+x**(n+1)/factorial(n+1)/(1-x/(n+2))

u=Q(1,2**16)
assert kernel(u)<=5*u
assert kernel(u)/(1-kernel(u))<Q(1,4096)
eps=Q(1,2**20)
q=8*(2*Q(1,4096)+88*eps)
assert q<Q(1,128)
b=32*eps/(1-Q(1,128))
assert (Q(7,8)**16-96*b-(16*b)**2)>Q(1,9)
assert sum(Q(9,4)**i/factorial(i) for i in range(7))>9
assert 2+Q(46,94)+Q(46*45,6*47**2)>Q(5,2)
w=Q(2,5)**16
assert kernel(w)/(1-kernel(w))<10*w
q2=8*(2*10*w+88*Q(16,2**27))
assert q2<Q(1,6000)
assert exp_bound(Q(8*94,93))<6000
assert Q(19,400)*Q(141,2)-Q(17,60)>Q(17,20)
ep=(128+Q(1,47))/2**27
w13=Q(1,2**14)
assert kernel(w13)/(1-kernel(w13))<Q(1,2048)
assert 8*(Q(2,2048)+88*ep)<Q(1,64)
assert 32*eps*Q(64,63)==Q(1,32256)
r13=(Q(23,26)**16-Q(96,32256)-Q(16,32256)**2)/(1+Q(16,32256))
assert r13*sum(Q(2)**i/factorial(i) for i in range(10))>1
assert (Q(7,8)**16-96*b-(16*b)**2)/(1+16*b)>Q(1,9)
R=Q(64,63)/(1-2*(Q(1,2048)+4*ep))*Q(20,17)*Q(2,3)
assert R<Q(4,5)
assert R*Q(47,187)<Q(1,4)
d=Q(2,2048)+Q(4*260,2**27)
assert Q(13,19)<Q(7,10)
assert Q(7,10)+2*d/(1-2*d)<Q(3,4)
assert Q(874,1000)**8*Q(935,1000)>Q(1,8)+Q(1,20)+Q(1,7)
assert Q(1,4)+Q(1,512)<Q(1,3)
assert Q(1,224)<Q(1,14**2)
rho=Q(1,128)
off=Q(32)*26*rho**7/((1-rho)*(1-4*rho**8))
assert off<Q(1,90)
assert Q(1,9)-off>Q(1,10)
assert Q(64)/(1-rho)**2<66
assert 66**2<5000
rho2=Q(1,64)
off2=Q(32)*26*rho2**7/((1-rho2)*(1-4*rho2**8))
b2=32*128*Q(1,2**50)/(1-rho2)
assert exp_bound(Q(47,46))<3
same=Q(1,3**16)-96*b2-(16*b2)**2-off2
assert same>Q(1,50_000_000)
assert 64/(1-rho2)**2<67 and 67**2<5000
print(json.dumps(dict(same_tuning_lower=str(same),spatial_covariance_sum_cap=str(off),row_bound=str(q), endpoint_row_bound=str(q2),
    comparison_per_site=str(b), long_covariance_lower=str(Q(7,8)**16-96*b-(16*b)**2),
    upper_endpoint_ratio_power_lower=str(r13),poincare_in_mesh_units=str(R),speed_in_mesh_squared=str(R*Q(47,187)),
    loop_factor_bound=str(Q(7,10)+2*d/(1-2*d))),indent=2))

