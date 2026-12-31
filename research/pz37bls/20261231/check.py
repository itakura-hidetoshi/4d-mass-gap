from fractions import Fraction as Q
from math import exp, sin, cos, pi, fsum
# Singular score family for a two-state reversible bridge
for n in range(1,257):
    lam=1-Q(1,n)
    z=lam**(2*n)
    r2=Q(0)
    gain=Q(0)
    for l in (-1,1):
        for r in (-1,1):
            b=(l+r)*z/(1+l*r*z*z)
            for x in (-1,1):
                prob=(1+l*x*z)*(1+r*x*z)/8
                s=x-b
                score=s/2+2*s/4
                gain+=prob*(2*x*score-score*score)
                r2+=prob*b*b
    assert gain==1-r2 and gain>=Q(15,16)
print('256 singular Gram tests passed')
# Conditional derivatives in smooth positive densities on a circle
def check(beta):
    N=2048
    X=[2*pi*i/N for i in range(N)]
    S=[sin(x) for x in X]
    C=[cos(x) for x in X]
    rows=[]
    for i in range(0,N,32):
        weights=[exp(beta*(C[i]*C[j]+S[i]*S[j]-1)+.6*S[j]) for j in range(N)]
        Z=fsum(weights)
        P=[v/Z for v in weights]
        E=lambda v:fsum(p*x for p,x in zip(P,v))
        H=[beta*(C[i]*s-S[i]*c) for s,c in zip(S,C)]
        J=[-beta*(C[i]*c+S[i]*s) for s,c in zip(S,C)]
        h=E(H)
        j=E(J)
        v=E([(u-h)**2 for u in H])
        e=[h-t for t in H]
        de=[j+v-t for t in J]
        F=[S[i]*c+.3*s for c,s in zip(C,S)]
        dF=[C[i]*c for c in C]
        ddF=[-S[i]*c for c in C]
        # vector field U=partial_x. d=H, e_cond=H-h
        dd=E([a-2*b*c+(b*b-k)*f for a,b,c,k,f in zip(ddF,e,dF,de,F)])
        assert abs(E([b*b-k for b,k in zip(e,de)]))<1e-8
        assert abs(dd)<=E(list(map(abs,ddF)))+2*v**.5*E([x*x for x in dF])**.5+1.3*(2*E(list(map(abs,J)))+2*v)+1e-9
        rows.append((E(F),dd))
    return max(abs(z) for _,z in rows)
for b in (0,.125,1,8,64,512,4096):
    print('beta',b,'max abs second derivative',check(b))
