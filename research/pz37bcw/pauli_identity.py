"""Exact polynomial checks for the two finite matrix identities in the BCW note."""
import sympy as s

I, M = s.I, s.Matrix
one = s.eye(2)
Q = [one, M([[0,-1],[1,0]]), M([[I,0],[0,-I]]), M([[0,I],[I,0]])]
B = M(2,2,s.symbols("b:4"))
A = M(2,2,s.symbols("a:4"))
def check(expr):
    if any(s.expand(v) != 0 for v in expr):
        raise ArithmeticError(str(expr))
for q in Q:
    check(q.H*q-one)
    check([q.det()-1])
check(sum((q.H*B*q for q in Q),s.zeros(2))-2*s.trace(B)*one)
check([sum(s.trace(q.H*B*q*A.adjugate()) for q in Q)-2*s.trace(B)*s.trace(A)])
a,b,c,d = s.symbols("a b c d",real=True)
z,w = a+I*b,c+I*d
X = M([[z,w],[-s.conjugate(w),s.conjugate(z)]])
r = a*a+b*b+c*c+d*d
check(X.H*X-r*one)
check([X.det()-r])
print("Verified the Pauli conjugation sum, trace pairing, quaternion norm and determinant.")
