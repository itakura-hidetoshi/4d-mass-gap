"""Finite check of plaquette connectivity, the transport tree and the shifted probe."""
from itertools import product
def move(x,d,u=1):
    y=list(x)
    y[d]+=u
    return tuple(y)
def face(x,d,e):
    return {(x,d),(x,e),(move(x,e),d),(move(x,d),e)}
def check(n):
    m=2*n
    vertices=list(product(range(m+1),range(m+1),range(m+1),range(m)))
    full={(x,d) for x in vertices for d in range(3) if x[d]<m}
    assert len(full)==3*m*m*(m+1)**2
    probe=set().union(*(face((0,0,0,2*i),1,2) for i in range(n)))
    shifted=set().union(*(face((0,2,0,2*i),1,2) for i in range(n)))
    for E in [{e for e in full if e[1]==1},full]:
        active=set(probe&E)
        stack=list(active)
        while stack:
            x,d=stack.pop()
            for e in range(4):
                if e==d:continue
                for y in [x,move(x,e,-1)]:
                    new=(face(y,d,e)&E)-active
                    stack.extend(new)
                    active.update(new)
        if E==full:
            assert active==E
            for x,d in E:
                p=move(x,d)
                while p[3]>=0:
                    p=move(p,3,-1)
                    assert (p,3) not in E
                for j in range(3):
                    while p[j]>0:
                        p=move(p,j,-1)
                        assert (p,j) not in E
                assert p==(0,0,0,-1)
        else:
            assert active=={e for e in E if e[0][1]==0}
            assert not shifted&active
        print('N',n,'edges',len(E),'active',len(active),'shift hits',len(shifted&active))
for n in [2,3,4,6]:check(n)
