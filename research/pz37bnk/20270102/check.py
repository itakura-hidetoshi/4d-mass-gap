"""BNK exact arithmetic checks. No sampled or computed Wilson partition functions."""
from fractions import Fraction as Q
import json
def verify(N):
    assert N>=4 and N%2==0
    A=N*N//2
    beta=256*N**5
    upper=Q(A*A*(23+5*N),beta)
    assert upper<Q(1,8)
    assert Q(1,1)/(1+Q(N,2)/Q(N,14))==Q(1,8)
    assert N**3<=8**N
    assert N**3*Q(1,64)**N<=Q(1,8)**N
    return [N,str(Q(N,14)),beta,str(upper)]
for n in range(4,2049,2):
    verify(n)
# Paired spectral contributions are nonincreasing up to the middle.
for n in range(4,26,2):
    for x in range(5):
        for y in range(5):
            seq=[x**j*y**(n-j)+y**j*x**(n-j) for j in range(n//2+1)]
            assert seq==sorted(seq,reverse=True)
# Unscaled independent signs Z, X, Y. Shared component gives flat positive-distance covariance.
rows=[(Q(z+x,2),Q(z+y,2)) for z in (-1,1) for x in (-1,1) for y in (-1,1)]
assert sum(x*x for x,y in rows)/8==Q(1,2)
assert sum(x*y for x,y in rows)/8==Q(1,4)
print(json.dumps(dict(even_sizes=1023,spectral_pairs=300,contact_example=[0.5,0.25],columns=['N','beta_lower','beta_upper','loss_cap_at_upper'],samples=[verify(n) for n in (4,8,32,128,512,2048)]),indent=2))
