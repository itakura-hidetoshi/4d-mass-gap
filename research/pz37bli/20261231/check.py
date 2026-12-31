from fractions import Fraction as Q
from math import isqrt
from itertools import product
for n in range(1,9):
    for p in range(1,19):
        for j in range(n+n*p+n*p*p):
            k=j
            for _ in range(2):
                if k>=n: k=(k-n)//p
            assert k<n
print("two-layer reach: all 144 capacity cases")
for N in (4096,16384,65536,2**20,2**30):
    n=(N+3)//4
    m=3*(2*N)**2*(2*N+1)**2
    p=isqrt((m-1)//n)+1
    slots=(N//8)*(N//2)**3
    assert n+n*p+1000*N < m <= n+n*p+n*p*p
    assert slots>=n*p and n*(p//2)>1000*N
    print("N,n,p,hub capacity",N,n,p,slots)
for a,w,b in product(range(1,30),range(15),range(1,13)):
    h=Q(max(0,a-w)**2,4*b)
    if 2*w<=a: assert Q(a*a,b)<=16*h
    if Q(a*a,b)>=16*h: assert a<=2*w
for r in range(2000): assert (r+1)**3<=4*(r**3+1)
print("moving predictor endpoint and cube inequality OK")
def cost(x,k): return sum(abs(z+x)**k for z in (0,0,3))
grid=[Q(i,10) for i in range(-40,41)]
assert [min(grid,key=lambda x:cost(x,k)) for k in (1,2)]==[0,-1]
for n in range(1,9):
    T=sum(i*i-3 for i in range(n))
    C={(i,j):i-2*j for i in range(n) for j in range(i+1,n)}
    square=sum((T+sum(s[i]*s[j]*v for (i,j),v in C.items()))**2 for s in product((-1,1),repeat=n))
    assert square==2**n*(T*T+sum(v*v for v in C.values()))
print("joint cost sign identity and L1/L2 counterexample OK")
