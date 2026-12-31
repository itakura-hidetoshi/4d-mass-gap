from fractions import Fraction as Q
from itertools import product
for N in range(2,300):
    new=list(range(4,2*N,8))
    old=list(range(0,2*N,8))
    assert len(new)==(N+1)//4 and len(old)==(N+3)//4
    assert all(abs(j-k)>=4 for j in new for k in old)
print("interleaved supports N=2..299: OK")
for N in [4,8,16,32,64,128]:
    r=Q(N,N+1)
    C=[r**k for k in range(2*N+1)]
    # Half-line AR sample, not periodic Wilson data
    K=sum(C[abs(i-j)]-C[i+j+1] for i in range(N) for j in range(N))
    assert C[N-1]<=C[1]
    assert K>=(N//4)**2*(C[N//4]-C[N//2])
    for q in range(1,N):
        assert K<=N*(2*q-1)+N*N*(C[q]-C[2*N])
    print("N, K/N^2, common margin upper",N,float(K/N**2),float(C[N-1]-C[1]))
for m in range(1,9):
    for A in product([0,1],repeat=m):
        v=[1]*m+[4]*m
        u=list(A)+[4]*m
        norm=sum(a*a for a in v)
        assert 4*sum((a-b)**2 for a,b in zip(v,u))<norm
        assert 4*sum(a*b for a,b in zip(v,u))>norm
print("amplification algebra: all 510 subset cases OK")
for x,y in product(range(-4,5),repeat=2):
    def cost(s):
        return sum((x+s*u)**2+(y+s*v)**2 for u,v in product([-1,1],repeat=2))
    assert cost(2)-cost(1)==24
print("two centered correction channels: squared drop OK")
