"""Exact rational checks of the short inequalities used in the BNH proof.
No Monte Carlo, floating-point quadrature, or assumed periodic integral values.
The large powers are compared by Bernoulli blocks, not by subtracting traces.
"""
from fractions import Fraction as Q
import json

def certificate(L):
    assert isinstance(L,int) and L >= 47
    h=(L-1).bit_length()
    assert h>=6 and 2**(h-1)<L<=2**h
    N=3*L**3
    k=12*L
    a=Q(1,L)
    j=1024*L*h
    eta2=a*a/(26624**2*N)
    assert 13**2*eta2*N==a*a/(2048**2)
    assert N*1025*13**2*eta2/a<=a/2048
    assert eta2>Q(1,3072*L**4)**2
    c=a/2048
    F=1+a/512
    m0=1-a/8
    m1=1/(1+a/8)
    M=F*m1
    assert M*(1+a/16)<=1
    K=9*N*k*k
    assert K==3888*L**5 and K<2**(12+5*h)
    assert F**8*M**(-8)==m1**(-8)<2 and 2*K<2**(64*h)
    assert j==16*L*(64*h)==32*L*(32*h)
    assert 1+16*L*(a/16)==2 and 1+32*L*(a/32)==2
    u_cap=Q(2*K,2**(64*h))
    assert u_cap< Q(1,2)
    assert 1+2*u_cap**4<=2
    # Use (1-eta/2)^2 >= 1-a/2048, exp(-4c)>=1-4c.
    assert F**4<=1/(1-a/128)
    assert 1/((1-a/128)*(1-4*c))<=1+a/64
    r0=(1-a/2048)*(1-4*c)*m0**8/M**4
    r1=M**4/(1-4*c)
    lo=1-9*a/16
    hi=1-7*a/16
    assert r0>=lo+a/32 and r1<=hi-a/32
    assert r0/lo>=1+a/32 and hi/r1>=1+a/32
    assert 16*K**4<32*K**4<2**(32*h)
    return dict(L=L,h=h,periods=[j,2*j,4*j],eta_cap_squared=str(eta2),
                lower_margin_in_mesh_units=str((r0-lo)/a),
                upper_margin_in_mesh_units=str((hi-r1)/a),
                bit_slack=32*h-(32*K**4).bit_length(),passed=True)

rows=[certificate(L) for L in range(47,2049)]
extra=[certificate(2**n+d) for n in range(12,25) for d in (-1,0,1)]
print(json.dumps(dict(integer_range=[47,2048],additional_cases=len(extra),
    checked=len(rows)+len(extra),minimum_bit_slack=min(r['bit_slack'] for r in rows+extra),
    samples=[certificate(L) for L in (47,64,128,256,512,1024,2048,2**24+1)]),indent=2))
