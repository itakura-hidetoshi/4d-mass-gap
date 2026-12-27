"""Finite checks for BIU. No continuum or uniform-gap inference."""
from fractions import Fraction as Q
from math import factorial as fac, exp, cos, pi, isclose
from itertools import product
import json

def moment(i,j):
    return Q(fac(i)*fac(j),fac(i+j+1))

def check():
    pairs=rows=flips=0
    for a,b,x,y in product(range(1,10),range(1,10),range(-4,5),range(-4,5)):
        p=Q(a*x+b*y,a+b)
        loss=(a*(x-p)**2+b*(y-p)**2)/(a+b)
        exchange=Q(2*a*b*(x-y)**2,(a+b)**2)
        assert exchange==2*loss
        assert loss==Q(a*x*x+b*y*y,a+b)-p*p
        pairs+=1
    for i,j in product(range(32),repeat=2):
        assert moment(i+1,j)+moment(i,j+1)==moment(i,j)
        assert (i+1)*moment(i,j+1)==(j+1)*moment(i+1,j)
        rows+=1
    for b in [-2,-1,0,1,2]:
        for k in range(129):
            t=k*pi/128
            r=exp(-b*(6+6*cos(t)))/exp(-b*(6-6*cos(t)))
            assert isclose(r,exp(-12*b*cos(t)),rel_tol=1e-12)
            flips+=1
    # Coordinate deletion. Zero common kernel in each dimension, mean gap 1/d.
    dims=[2,4,8,16,32,64,128]
    for d in dims:
        x=[Q(i+1) for i in range(d)]
        norm=sum(v*v for v in x)
        assert sum(x[i]**2 for i in range(d))/d==norm/d
    print(json.dumps(dict(exchange_cases=pairs,conditional_moment_checks=rows,flip_cases=flips,
        coordinate_mean_gap=[str(Q(1,d)) for d in dims])))

if __name__=="__main__":
    check()
