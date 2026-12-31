"""BLT. Independent finite checks. No continuum extrapolation."""
from fractions import Fraction as Q
from math import exp, sin, cos, pi, fsum
worst=0
for t in [0, .01, .5, 1, 4, 16, 64, 256, 1024, 4096]:
    n=8192
    sums=[[] for _ in range(5)]
    for i in range(1,n):
        theta=i*pi/n
        z=cos(theta)
        w=exp(t*(z-1))*sin(theta)**2
        d=t*(1-z*z)-3*z
        g=228*(d+2*z)-2*d**3
        j=228*(-2*t*z-1)+6*d*d*(2*t*z+3)
        s=d*g+(1-z*z)*j
        assert s+200<=2000*abs(d)+1e-7
        for a,v in zip(sums,[1,abs(d),d*d-1-5*z*z,d**4-72*d*d,s]):
            a.append(w*v)
    mass,ab,err,margin,st=map(fsum,sums)
    assert ab/mass>=.1 and margin<0
    worst=max(worst,abs(err)/mass,abs(st)/mass)
    print('angle',t,ab/mass,err/mass,st/mass)
assert worst<1e-7
count=hit=0
for r in [Q(i,i+1) for i in range(1,18)]:
    for n in range(1,33):
        lam=r**n
        a=[(r**j-r**(2*n-j))/(1-r**(2*n)) for j in range(n+1)]
        assert a[0]==1 and a[-1]==0
        for j in range(1,n):
            assert (1+r*r)*a[j]==r*(a[j-1]+a[j+1])
        L=2*lam**2/(1-lam**2)
        energy=2*sum((y-r*x)**2 for x,y in zip(a,a[1:]))/(1-r*r)
        assert energy==L
        c=Q(15,16)
        ok=31*lam**2<=1
        assert (2*c-c*c*(1+L)>=c)==ok==(1/(1+L)>=c)
        assert L<=2*sum((1-Q(j+1,n)-r*(1-Q(j,n)))**2 for j in range(n))/(1-r*r)
        count+=1
        hit+=ok
print('exact bridge cases, pass, fail',count,hit,count-hit)
