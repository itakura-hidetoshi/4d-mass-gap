from fractions import Fraction as Q
from itertools import product
n=0
for a,b,c in product(range(-6,7),repeat=3):
    if a<0 and a*c<b*b:
        assert a*b*b-2*b*b*a+c*a*a>0
        n+=1
print("Gram strict improvements",n)
n=0
for x,y,k in product(range(11),range(11),range(21)):
    w=Q(k,20)
    m=w*x+(1-w)*y
    b=w*x*x+(1-w)*y*y
    if m>0:
        p=w*(x>=m/2)+(1-w)*(y>=m/2)
        assert m*m/(4*b)<=p
        n+=1
print("Response tests",n)
n=0
for q,i in product(range(1,101),range(1,101)):
    a=Q(i,100*q)
    c=Q(1,2)
    K=Q(1,4)
    if 4*K*q*a<=c:
        z=1-c*a
        assert q*(1-z)-2*q*q*(1-z)**2>=c*q*a/2
        assert z**q-z**(2*q)>=(c*q*a/2)**2/16
        n+=1
print("Moment windows",n)
for q in [4,16,64,256]:
    z=1-Q(1,4*q)
    assert (z**q-z**(2*q))/2>Q(1,16)
    assert Q(1,16)+Q(q,2)-q*q<0
print("Mixed UV counterexamples OK")
