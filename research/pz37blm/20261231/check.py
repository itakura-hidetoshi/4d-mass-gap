from itertools import product,combinations
from fractions import Fraction as Q
import numpy as np
def shift(x,i,d=1):
    z=list(x)
    z[i]+=d
    return tuple(z)
for n in (2,3,4):
    vertices=list(product(range(n),repeat=4))
    edges=[(x,i) for x in vertices for i in range(4) if x[i]+1<n]
    tree=set()
    for x in vertices[1:]:
        i=max(j for j,a in enumerate(x) if a)
        tree.add((shift(x,i,-1),i))
    columns={e:k for k,e in enumerate(e for e in edges if e not in tree)}
    faces=[(x,i,j) for x in vertices for i,j in combinations(range(4),2) if max(x[i],x[j])+1<n]
    D=np.zeros((len(faces),len(columns)))
    for k,(x,i,j) in enumerate(faces):
        for a,b,c in [(x,i,1),(shift(x,i),j,1),(shift(x,j),i,-1),(x,j,-1)]:
            if (a,b) in columns: D[k,columns[a,b]]=c
    assert len(columns)==3*n**4-4*n**3+1
    np.linalg.cholesky(D.T@D)
    P=D@np.linalg.solve(D.T@D,D.T)
    error=np.max(np.abs((P*P).sum(axis=1)-np.diag(P)))
    assert error<1e-9
    assert np.min(np.diag(P)) >= (n**4-1)/(2*n**4)-1e-9
    assert abs(np.trace(P)-len(columns))<1e-8
    print("open side, faces, rank, average diagonal",n,len(faces),len(columns),round(np.trace(P)/len(faces),7))
for T in (4,8,16,32):
    r=Q(T,T+1)
    C=[r**k+r**(2*T-k) for k in range(2*T+1)]
    for i,j in product(range(T),repeat=2):
        K=C[abs(i-j)]-C[i+j+1]
        assert K==r**abs(i-j)*(1-r**(2*min(i,j)+1))*(1-r**(2*T-2*max(i,j)-1))
        assert K>=0
print("exact mirror kernel controls: OK")
