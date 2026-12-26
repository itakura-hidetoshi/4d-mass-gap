"""BHU finite diagnostics. Integer arithmetic only. Does not sample the Gibbs law."""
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
    def edges(x,i,j):
        return {(x,i),(x,j),(sh(x,i,1),j),(sh(x,j,1),i)}
    center={f for f in inc if len(arms & edges(*f))==3}
    assert len(center)==6
    rest=inc-center
    radial={}
    for z in range(2):
        for i,b in X:
            a=sh(O,0,z)
            radial[(sh(a,i+1,-1) if b else a,i+1)]=(z,2*i+b)
    layers=[set(),set()]
    axial=0
    for f in rest:
        support=arms & edges(*f)
        if any(i==0 for _,i in support):
            assert len(support)==1
            axial+=1
        else:
            nodes=[radial[u] for u in support]
            z=nodes[0][0]
            assert all(t==z for t,_ in nodes)
            ab=sorted(i for _,i in nodes)
            if len(ab)==1: ab.append(6)
            assert len(ab)==2 and ab[0]//2!=ab[1]//2
            layers[z].add(tuple(ab))
    assert axial==30 and len(layers[0])==len(layers[1])==18
    assert layers[0]==layers[1]
    def parity(p): return sum(i>j for i,j in combinations(p,2))%2
    for i,(p,b) in enumerate(S):
        for j,(q,c) in enumerate(S):
            assert B[i][j]==30*(i==j)+6*(p==q and b!=c)+4*(parity(p)!=parity(q))
    def rot(g,i):
        a,b,c=g
        return ((b+(-1 if a else 1)*i[0])%3,c^i[1])
    def comp(g,h): return (g[0]^h[0],*rot(g,h[1:]))
    def gen(i,j): return (int(i[0]!=j[0]),(i[0]+j[0])%3 if i[0]!=j[0] else 0,i[1]^j[1])
    R=list(product(range(2),range(3),range(2)))
    pairs=list(permutations(X,2))
    for g,h in product(R,repeat=2):
        assert all(rot(comp(g,h),i)==rot(g,rot(h,i)) for i in X)
        hits=sum(comp(gen(i,j),g)==h for i,j in pairs)
        assert hits==4*(h[0]!=g[0])+6*(h==(g[0],g[1],1-g[2]))
    for i,j in pairs:
        t=gen(i,j)
        moving={a for a in X if rot(t,a)!=a}
        active=set()
        for k,b in moving:
            sign=1-2*b
            y=sh(O,k+1,sign)
            base=O if sign==1 else y
            active.update([(base,k+1),(sh(base,0,1),k+1),(y,0)])
        touched={f for f in inc if edges(*f)&active}
        assert len(touched)==(56 if i[1]==j[1] else 72)
        axial_only=[f for f in touched-center if any(d==0 for x,d in edges(*f)&active)]
        assert len(axial_only)==5*len(moving)
        assert len(touched-center)-len(axial_only)==(32 if len(moving)==4 else 36)
    # Signed permutation of 18 links. Entries denote source slot and inversion bit.
    def pull(g):
        inv=next(h for h in R if comp(g,h)==(0,0,0))
        return {(i,j):( (rot(inv,i),j), g[2] if j!=1 else 0) for i,j in product(X,range(3))}
    assert len({tuple(pull(g).values()) for g in R})==12
    for g,h in product(R,repeat=2):
        p,q=pull(g),pull(h)
        assert pull(comp(g,h))=={k:(q[u][0],c^q[u][1]) for k,(u,c) in p.items()}
    for c in range(3):
        trans=(1,c,0)
        for parity_bit in range(2):
            assert {comp(trans,g) for g in R if g[0]==parity_bit}=={g for g in R if g[0]!=parity_bit}
        moving={2*i+b for i,b in X if rot(trans,(i,b))!=(i,b)}
        for layer in layers:
            used={e for e in layer if moving.intersection(e)}
            assert len(used)==16
            assert used=={(i,j) for i,j in combinations(range(7),2) if i//2!=j//2 and moving.intersection((i,j))}
    for i,b in X:
        y=sh(O,i+1,1-2*b)
        assert sum((y,0) in edges(*f) for f in rest)==5
    # exact check of 52 sqrt(3) and intermediate bound
    assert 52**2*3*9<272**2<288**2
    # Exhaustive cyclic Wilson words. Noncommuting letters are distinct edges.
    def word(f):
        x,i,j=f
        return (((x,i),1),((sh(x,i,1),j),1),((sh(x,j,1),i),-1),((x,j),-1))
    def dihedral(w):
        for s in [w,tuple((e,-a) for e,a in reversed(w))]:
            for j in range(4):yield s[j:]+s[:j]
    def outward(letter):
        e,s=letter
        return e in radial and s==1-2*(radial[e][1]%2)
    oriented={}
    for f in rest:
        w=word(f)
        assert {e for e,_ in w}==edges(*f)
        occ=edges(*f)&arms
        if any(i==0 for _,i in occ):
            oriented[f]=next(v for v in dihedral(w) if v[0][0] in arms and v[0][1]==1)
            assert all(e not in arms for e,s in oriented[f][1:])
        else:
            oriented[f]=next(v for v in dihedral(w) if outward(v[0]) and
                all(e not in arms for e,s in v[1:5-len(occ)]) and
                (len(occ)==1 or outward((v[-1][0],-v[-1][1]))))
    assert len(oriented)==66
    def edge_arm(i,b,j):
        t=sh(O,i+1,1-2*b)
        if j==1:return t,0
        return sh(t if b else O,0,int(j==0)),i+1
    for c in range(3):
        s=(1,c,0)
        tr={edge_arm(*i,j):edge_arm(*rot(s,i),j) for i,j in product(X,range(3))}
        assert set(tr)==set(tr.values())==arms
        transport=lambda w:tuple((tr.get(e,e),a) for e,a in w)
        for f in center:
            assert sum(transport(word(f)) in set(dihedral(word(q))) for q in center)==1
        counts=Counter()
        for f,w in oriented.items():
            u=transport(w)
            if u==w:continue
            assert u[1:3]==w[1:3]
            if w[0][0][1]==0:
                assert u[1:]==w[1:]
                counts['vertical']+=1
            else:
                z,i=radial[w[0][0]]
                assert radial[u[0][0]]==(z,2*((c-i//2)%3)+i%2)
                if w[-1][0] in arms:
                    _,j=radial[w[-1][0]]
                    assert radial[u[-1][0]]==(z,2*((c-j//2)%3)+j%2)
                else:assert u[-1]==w[-1]
                counts[z]+=1
        assert counts=={0:16,1:16,'vertical':20}
    return dict(checked_signed_words=len(inc),central_permutations=3,external_words=len(oriented),signed_actions=12,composition_checks=144,parity_bijections=6,horizontal_per_swap_per_layer=16,rows_verified=144,cheap_swap=[56,4,20,16,16],vertical=axial,layers=[len(s) for s in layers],group_order=len(S),multiplicities=sorted(T.values()),diameter=max(words.values()),arms=len(arms),incidence=len(inc),uniform_projection_gap="2/5")


def boundary(L):
    box=set(product(range(L),repeat=4))
    def shift(x,i,d):return tuple(a+(d if k==i else 0) for k,a in enumerate(x))
    inc={(y,*sorted((i,j))) for x in box for i,j in permutations(range(4),2) for y in (x,shift(x,j,-1))}
    periodic={(x,i,j) for x in box for i,j in combinations(range(4),2)}
    core={(x,i,j) for x,i,j in periodic if x[i]<L-1 and x[j]<L-1}
    assert periodic<=inc and len(inc-core)==24*L**3-6*L**2 and len(periodic-core)==12*L**3-6*L**2
    if L%4==0:
        centers=set(product(range(1,L,4),repeat=4))
        stars={(y,0,j) for x in centers for j in range(1,4) for y in (x,shift(x,j,-1))}
        assert len(stars)==6*len(centers) and stars<=core and 256*len(centers)==L**4
    # Reflection of elementary cells at an arbitrary coordinate cut h
    if L%2==0:
        for h in range(L):
            r=lambda x:(2*h-1-x)%L
            side={(h+j)%L for j in range(L//2)}
            assert {r(x) for x in side}==set(range(L))-side
            for length in range(1,L//2+1):
                arc={(h+j)%L for j in range(length)}
                assert arc|{r(x) for x in arc}=={j%L for j in range(h-length,h+length)}
    for i,j in combinations(range(4),2):
        rem=sorted(set(range(4))-{i,j})
        def code(f):
            x=f[0]
            return (x[i],x[j],*(x[d] for d in rem))
        top={(a,b) for a,b in product(range(L),repeat=2) if max(a,b)==L-1}
        low={(-1,a) for a in range(L)}|{(a,-1) for a in range(L)}
        for subset,plane in [(periodic-core,top),(inc-core,top|low)]:
            src=[code(f) for f in subset if f[1:]==(i,j)]
            assert len(src)==len(set(src))
            assert set(src)=={(*p,a,b) for p,a,b in product(plane,range(L),range(L))}
    return dict(L=L,internal=len(core),periodic_rim=len(periodic-core),infinite_rim=len(inc-core))
def cut(L):
    # One-coordinate reduction: a face spans an interval or is at an endpoint.
    n=L//2
    cases=0
    for h in range(L):
        mir=lambda x:(2*h-1-x)%L
        plus=lambda x:(x-h)%L<n
        for x,parallel in product(range(L),range(2)):
            cells=lambda x:{x} if parallel else {x,(x-1)%L}
            y=(2*h-parallel-x)%L
            assert cells(y)=={mir(c) for c in cells(x)}
            p=any(plus(c) for c in cells(x))
            m=any(not plus(c) for c in cells(x))
            assert (p and m)==(y==x)
            assert p or m
            # For one marked face, copied coefficient has total integer mass two.
            assert (len({x,y}) if p else 0)+(len({x,y}) if m else 0)==2
            for c in cells(x):
                if plus(c):assert p and mir(c) in cells(y)
            cases+=1
        for r in range(1,L):
            old={(h+i)%L for i in range(r)}
            take={i for i in old if plus(i)}
            new=take|{mir(i) for i in take}
            assert len(new)==2*min(r,n)>r
            assert new=={i%L for i in range(h-min(r,n),h+min(r,n))}
    return dict(L=L,checked=cases)
print(json.dumps(dict(cuts=[cut(L) for L in range(2,66,2)],group=group(),boxes=[dict(test(L),**boundary(L)) for L in range(1,9)]),indent=2))
