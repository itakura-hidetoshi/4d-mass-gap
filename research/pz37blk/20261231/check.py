from fractions import Fraction as Q
from itertools import product

def mul(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]

def squares(A):
    return sum(x*x for a in A for x in a)
for d in range(1,7):
    n=2**d
    I=range(n)
    H=[[(-1)**((i&j).bit_count()) for j in I] for i in I]
    assert mul(H,H)==[[n*(i==j) for j in I] for i in I]
    for k in range(4):
        Z=[[((i*j+3*(i+j)+k)%11-5)*(k!=0 or i==j) for j in I] for i in I]
        W=mul(mul(H,Z),H)
        assert sum(W[i][i] for i in I)==n*sum(Z[i][i] for i in I)
        assert squares(W)==n*n*squares(Z)
        G=sum(Z[i][i]**2 for i in I)
        Gp=sum(W[i][i]**2 for i in I)
        assert ((squares(W)-Gp<=n*n*(squares(Z)-G))==(n*n*G<=Gp))
        if k==0:
            assert Gp==n*sum(Z[i][i] for i in I)**2
    print("Walsh trace, squared sum, diagonal comparison",n)
for N in range(3,35):
    C=[Q(2,3)**k+Q(3,4)**k for k in range(N)]
    for q in range(1,N-1):
        g=C[q]-(N-1-q)*(C[q]-C[q+1])
        r=C[q]*(C[q+1]/C[q])**(N-1-q)
        assert min(C[1:])>=r>=g
groups={}
for a,b in product((-1,1),repeat=2):
    groups.setdefault(a+b,[]).append((a,b))
cross=sum(Q((a-c)*(b-d),4*len(g)) for g in groups.values() for a,b in g for c,d in g)
assert cross==-1
print("Convex and ratio bounds N=3..34, replica off-diagonal",cross)
