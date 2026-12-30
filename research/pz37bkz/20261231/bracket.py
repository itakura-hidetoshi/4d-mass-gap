"""Exact witness in a commuting set of diagonal directions. The calculation is local.
The Monte Carlo below tests the integration identity on a torus only."""
import sympy as s
import numpy as np
u,x,y,z=s.symbols('u x y z', real=True)
a,m1,m2=s.symbols('a m1 m2', real=True)
H=-a*sum(map(s.cos,[u,x,y,z]))
V=m1*H.diff(x)
Z=m2*H.diff(x)**2+m1*H.diff(x,x)*(H.diff(y)-H.diff(u))
def bracket(f,g):
    return s.det(s.Matrix([[h.diff(t) for t in [x,y,z]] for h in [H,f,g]]))
p=s.factor(bracket(Z,V))
L=s.factor(bracket(p,V))
at={x:0,y:u,z:s.pi/2}
assert s.simplify(Z.subs(at))==0
assert s.simplify(p.subs(at)+a**4*m1**2*s.cos(u))==0
print("p =",p)
print("Z, p at witness", Z.subs(at),p.subs(at))
# Periodic toy Hamiltonian and M=cos(u). No SU(2) expectations estimated here.
k=.8
rng=np.random.default_rng(8491)
def data(n):
    args=rng.vonmises(0,k,size=(4,n))
    return np.array([s.lambdify((u,x,y,z),f.subs({a:k,m1:-s.sin(u),m2:-s.cos(u)}),'numpy')(*args)
                     for f in [V,Z,p,L]])
v0,z0,p0,l0=data(100000)
t=(p0@p0)/(l0@l0)
v1,z1,p1,l1=data(200000)
err=z1*l1+p1**2
assert abs(err.mean())<6*err.std()/np.sqrt(len(err))
print("torus t",t,"orthogonality identity error",err.mean(),"SE",err.std()/np.sqrt(len(err)))
for r in [0,t/4,t]:
    b=np.mean(abs(z1+r*l1))
    print("torus",r,"mean absolute acceleration",b,"q",np.mean(abs(v1))**2/b)
