import json
from fractions import Fraction as Q
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def reflect(x,v):return [2*dot(x,v)*a-b for a,b in zip(v,x)]
ts=[]
for m in [1,2,4,16,64,256,1024,4096]:
    w=[Q(2,m)]
    y=1+w[0]
    while len(w)**2<m:
        d=len(w)
        a=[Q(0)]*(2*d)
        for i,b in enumerate(w):
            a[i]+=2*y*b
            a[d+i]+=b
            a[d-i]+=b
        y=2*y*y-1
        w=a
    w=[v/y for v in w]
    assert min(w)>=0 and sum(w)==1-1/y
    for t in [Q(0),Q(1,3),Q(1,2),Q(1)]:
        v=[(1-t*t)/(1+t*t),2*t/(1+t*t)]
        e=[Q(1),Q(0)]
        z=e
        x=2*v[0]**2-1
        a,b=Q(1),x
        val=0
        for c in w:
            assert z[0]==a
            val+=c*a
            z=reflect(reflect(z,v),e)
            a,b=b,2*x*b-a
        assert Q(2,3)<=val*(1+m*(1-v[0]**2))<=Q(4,3)
    ts.append([m,len(w)-1,float(sum(i*c for i,c in enumerate(w)))])
print(json.dumps(dict(columns=['m','degree','weighted_step_count'],cases=ts,wilson_sampling=False),indent=2))
