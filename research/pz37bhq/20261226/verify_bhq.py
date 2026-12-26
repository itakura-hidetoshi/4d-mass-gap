"""BHQ finite diagnostics. Integer arithmetic only. Does not sample the Gibbs law."""
from itertools import product,permutations,combinations
from collections import Counter,deque
import json

def test(L):
    C=range(L)
    top={(x,y) for x,y in product(C,repeat=2) if max(x,y)==L-1}
    low={(-1,y) for y in C}|{(x,-1) for x in C}
    assert top.isdisjoint(low)
    assert len(top)==2*L-1 and len(low)==2*L
    vertices=set(product(C,repeat=4))
    def up(x,i):return tuple((y+(i==j))%L for j,y in enumerate(x))
    rest={(x,i) for x in vertices for i in range(4) if i or x[0]==L-1}
    increments={(up(x,0),j) for x in vertices if x[0]<L-1 for j in range(1,4)}
    assert len(rest)==3*L**4+L**3
    assert len(increments)==3*(L**4-L**3)
    assert increments=={(x,j) for x,j in rest if x[0] and j}
    counts=Counter()
    if L%2==0:
        n=L//2
        for x,(i,j) in product(vertices,combinations(range(4),2)):
            edges=((x,i),(up(x,i),j),(up(x,j),i),(x,j))
            for k in range(4):
                plus=all(y[k]<n if d==k else y[k]<=n for y,d in edges)
                minus=all(y[k]>=n or (d!=k and y[k]==0) for y,d in edges)
                assert plus or minus
                assert (plus and minus)==(k not in (i,j) and x[k] in (0,n))
                r=lambda h:(-h-(k in (i,j)))%L
                assert r(r(x[k]))==x[k]
                counts[2*plus+minus]+=1
        assert counts[1]==counts[2] and counts[3]==24*L**3
    return dict(L=L,residual=len(rest),increments=len(increments),boundary=[6*L*L*len(x) for x in (top,top|low)],cuts=dict(counts))

def group():
    S=list(product(permutations(range(3)),range(2)))
    E=S[0]
    def mul(g,h):
        p,b=g
        q,c=h
        return tuple(p[q[i]] for i in range(3)),b^c
    X=list(product(range(3),range(2)))
    T=Counter()
    for (i,b),(j,c) in permutations(X,2):
        t=tuple(j if k==i else i if k==j else k for k in range(3)),b^c
        T[t]+=1
    assert len(T)==7 and sorted(T.values())==[4]*6+[6]
    words={E:0}
    queue=deque([E])
    while queue:
        g=queue.popleft()
        for t in T:
            h=mul(t,g)
            if h not in words:
                words[h]=words[g]+1
                queue.append(h)
    assert len(words)==12 and max(words.values())==2
    # 60 times the uniform averaged projection on the regular representation
    B=[[30*(g==h)+sum(n for t,n in T.items() if mul(t,g)==h) for h in S] for g in S]
    A=[[int(g==h) for h in S] for g in S]
    for v in [12,24,36]:
        A=[[sum((B[i][k]-v*(i==k))*A[k][j] for k in range(12)) for j in range(12)] for i in range(12)]
    assert all(x==48*36*24//12 for r in A for x in r)
    v=[(1 if p[0]==0 else -1 if p[0]==1 else 0) for p,b in S]
    assert all(sum(x*y for x,y in zip(r,v))==36*z for r,z in zip(B,v))
    def sh(x,i,d):return tuple(a+(d if k==i else 0) for k,a in enumerate(x))
    O=(0,)*4
    arms=set()
    for i,sign in product(range(1,4),(-1,1)):
        y=sh(O,i,sign)
        base=O if sign==1 else y
        arms.update([(base,i),(sh(base,0,1),i),(y,0)])
    inc=set()
    for x,i in arms:
        for j in set(range(4))-{i}:
            for y in (x,sh(x,j,-1)):inc.add((y,*sorted([i,j])))
    assert len(arms)==18 and len(inc)==72
    return dict(group_order=len(S),multiplicities=sorted(T.values()),diameter=max(words.values()),arms=len(arms),incidence=len(inc),uniform_projection_gap="2/5")

print(json.dumps(dict(group=group(),boxes=[test(L) for L in range(1,9)]),indent=2))
