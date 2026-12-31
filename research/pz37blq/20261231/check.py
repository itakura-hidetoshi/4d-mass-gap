from fractions import Fraction as F
for n in range(16,1016):
    a=F(1,n)
    k=F(1,8)
    assert (1-a)*F(2,3)>=F(1,2)
    assert a<=F(1,16) and k*2*(1-a)<=F(1,4)
    assert (1-a)*F(1,2)+a/(n+1)<F(1,2)
    assert a*a*(1-a)/4+a>=a
    d=(1-a)*F(2,9)+a*n/(n+1)**2
    b=(1-a)*F(1,9)+a*n*n/(n+1)**2
    assert d>=k/4 and b<=1
    if n>=256:
        q=n//128
        assert 16*q*a<=k
        assert q*a*d-2*(q*a)**2*b>=k*F(1,256)/8
print('1000 resolvent tests passed')
from math import sin,cos,exp,pi,fsum
for t in (0,.125,.25,1,8,64,512,4096):
    N=32768
    data=[]
    for i in range(N):
        x=pi*(i+.5)/N
        z=cos(x)
        a=sin(x)**2
        w=a*exp(t*(z-1))
        y=t*a
        d=y-3*z
        vd=(-2*t*z-3)*a
        data.append((w,z,y,d,vd))
    norm=fsum(s[0] for s in data)
    def E(f):
        return fsum(w*f(z,y,d,v) for w,z,y,d,v in data)/norm
    assert abs(E(lambda z,y,d,v:d*d-1-5*z*z))<1e-8
    assert E(lambda z,y,d,v:abs(v))<=9
    assert E(lambda z,y,d,v:abs(d))>=1/8208**.5
    for j in range(1,5):
        assert abs(E(lambda z,y,d,v:y**j-(2*j+1)*z*y**(j-1)))<1e-7
    print(t,'mean abs D',E(lambda z,y,d,v:abs(d)),'second moment',E(lambda z,y,d,v:d*d))
