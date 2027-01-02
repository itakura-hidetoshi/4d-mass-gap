"""Finite joint laws with exact arithmetic. No Wilson sampling."""
from fractions import Fraction as Q
from itertools import product
import json
def run(n):
    idx=list(product(range(n),repeat=2))
    w={i:Q(1+(7*i[0]+3*i[1]+i[0]*i[1])%11) for i in idx}
    p={i:w[i]/sum(w.values()) for i in idx}
    def mass(d,k):return sum(p[i] for i in idx if i[d]==k)
    def cond(d,v):
        a=[sum(p[i]*v[i] for i in idx if i[d]==k)/mass(d,k) for k in range(n)]
        return {i:a[i[d]] for i in idx}
    def refl(d,v):
        c=cond(d,v)
        return {i:2*c[i]-v[i] for i in idx}
    def norm(v):return sum(p[i]*v[i]**2 for i in idx)
    v={i:Q(i[0]-1) for i in idx}
    prev=None
    a=v
    for j in range(16):
        assert cond(0,v)==a
        b=cond(0,refl(1,a))
        prev,a=a,b if j==0 else {i:2*b[i]-prev[i] for i in idx}
        for d in (1,0):
            h={i:v[i]-Q(i[d]+j,7) for i in idx}
            assert norm(cond(d,h))==sum(p[i]*p[l]*h[i]*h[l]/mass(d,i[d])
                for i in idx for l in idx if i[d]==l[d])
            v2=refl(d,v)
            assert norm(v2)==norm(v) and refl(d,v2)==v
            v=v2
for n in [2,3,4,5]:run(n)
print(json.dumps(dict(sizes=[2,3,4,5],compressions=64,replica_checks=128,
    reflections=128,wilson_sampling=False),indent=2))
