from fractions import Fraction as Q
from itertools import product
from math import isqrt
for N in (256,1024,4096,2**16,2**24,2**30):
    m=3*(2*N)**2*(2*N+1)**2
    n=(N+3)//4
    p=isqrt((m-1)//n)+1
    assert n+n*p+100*N <= m <= n+n*p+n*p*p
    assert n*p <= (N//8)*(N//2)**3
    assert n*p>=N*p//4 and n*p*p>=m
    print(N,"n",n,"p",p,"matched",n*p,"capacity",n*p*p)
for v,s,r in product(range(9),range(9),range(-15,16)):
    w=Q(1,1+r*r)
    assert 2*s*v<=2*w*v*v+Q(s*s,2)*(1+r*r)
print("weighted Young: 2511 cases")
for n in range(1,6):
    for p in range(1,8):
        groups=[(i,j) for i in range(n) for j in range(p)]
        pairs=sum(i==k for i,j in groups for k,l in groups)
        assert pairs==n*p*p
        coeff=[(-1)**(i+j) for i,j in groups]
        score=[(i-j)%3-1 for i,j in groups]
        assert sum(a*b for a,b in zip(coeff,score))**2<=sum(a*a for a in coeff)*sum(b*b for b in score)
print("root-pair count and coefficient inequality: 35 cases")
for n in range(1,7):
    samples=list(product((-1,1),repeat=n))
    for m in (list(map(sum,samples)),[n*x[0] for x in samples]):
        norm=sum(x*x for x in m)*len(m)
        assert sum((x-y)**2 for x in m for y in m)==2*norm
        assert norm in (n*len(m)**2,n*n*len(m)**2)
print("replicas: independent and fully correlated controls OK")
