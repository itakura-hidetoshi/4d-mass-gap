from fractions import Fraction as Q
import json
out=[]
for m in (1,2,3,4,5,16,17,64,256,1024,4096):
    n=1
    while n*n<m: n*=2
    for j in range(102):
        l=Q(j,100) if j<=100 else Q(-1)
        x,y,p=2*l-1,1+Q(2,m),Q(2,m)
        i=1
        while i<n:
            x,y,p=2*x*x-1,2*y*y-1,2*(y+x)*p
            i*=2
        d=1+m*(1-l)
        assert d*p==y-x and y>=3
        if j<=100:
            assert Q(2,3)<=d*p/y<=Q(4,3)
            assert d*(2*p/y-d*(p/y)**2)>=Q(8,9)
    out.append([m,n-1,float(abs(p/y))])
print(json.dumps(dict(columns=['m','degree','abs_P_at_minus_one'],rows=out,wilson_sampling=False),indent=2))
