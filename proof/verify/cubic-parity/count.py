"""Integer check of parity-filtered face counts. No algebra packages."""
from itertools import combinations as pairs,product
from collections import Counter
from functools import lru_cache
if not __debug__:raise ValueError('Enable assertions')
T=['236','123','014','124','246','015','135','356','056','046']
E=[tuple(sorted(map(int,set(a)&set(b)))) for a,b in pairs(T,2) if len(set(a)&set(b))==2]
M=E+[(0,1),(0,4),(2,3),(2,4),(3,5),(5,6)]
def allpart(V):
    if not V:yield ();return
    for p in allpart(V[1:]):
        yield ((V[0],),)+p
        for j,c in enumerate(p):yield p[:j]+((V[0],)+c,)+p[j+1:]
def conn(c):
    s={c[0]}
    while 1:
        t=s|{b for a,b in E if a in s and b in c}|{a for a,b in E if b in s and a in c}
        if s==t:return len(s)==len(c)
        s=t
def weight(p):
    return Counter(tuple(sorted(next(i for i,c in enumerate(p) if x in c) for x in e)) for e in M)
def cost(K,x,B):
    # duplicates among parents have identical constraints
    B=[u for i,u in enumerate(B) if all(K[u][v]>0 for v in B[:i])]
    if any(K[x][u]==0 for u in B):return 0
    tight=[u for u in B if K[x][u]==1]
    mid=[u for u in B if K[x][u]==2]
    if len(tight)>=2:return 1
    if tight:
        y=tight[0]
        relevant=[u for u in mid if K[y][u]>=2]
        if any(3 in [K[y][u],K[y][v],K[u][v]] for u,v in pairs(relevant,2)):return 1
        return 2 if relevant else 3
    if len(mid)>=3 and any(K[u][v]>=2 for u,v in pairs(mid,2)):return 3
    return 6-min(2,len(mid))
def dim(K):
    @lru_cache(None)
    def d(S):
        if len(S)<2:return 0
        return min(cost(K,x,S[:i]+S[i+1:])+d(S[:i]+S[i+1:]) for i,x in enumerate(S))
    return d(tuple(range(len(K))))

def profiles(p,mode):
    """All rank arrays meeting the required edge parities and triangle inequalities."""
    W=weight(p)
    n=len(p)
    vertices=range(n)
    edges=list(pairs(vertices,2))
    assert len(p[0])>1
    for c in ([(0,)*n] if mode=='unsigned' else [(0,)+b for b in product(range(2),repeat=n-1)]):
        options=[range(4) if not W[a,b] else ((1,3) if c[a]^c[b] else (2,)) for a,b in edges]
        for vals in product(*options):
            K=[[0]*n for _ in vertices]
            for (a,b),z in zip(edges,vals):
                K[a][b]=K[b][a]=z
            if any(max(K[a][b],K[a][i],K[b][i])*2>K[a][b]+K[a][i]+K[b][i] for a,b,i in pairs(vertices,3)):
                continue
            principal=(not any(z and len(b)>1 for z,b in zip(c,p))
                       and all(z==c[a]+c[b] for (a,b),z in zip(edges,vals)))
            w=sum(k*W[e] for k,e in zip(vals,edges))
            yield K,w,principal

def check_all():
    hist=Counter()
    bad=[]
    seen=set()
    for raw in allpart(tuple(range(7))):
        assert raw not in seen
        seen.add(raw)
        if not all(conn(c) for c in raw):continue
        p=tuple(sorted(raw,key=lambda b:(-len(b),b)))
        n=len(p)
        if n in (1,7):continue
        mode='cut' if n<=4 or (n==5 and len(p[0])==2) else 'unsigned'
        row=(n,mode)
        hist[row,'parts']+=1
        for K,w,principal in profiles(p,mode):
            if principal:
                hist[row,'principal']+=1
                continue
            hist[row,'other']+=1
            if 2*dim(K)>=w:
                hist[row,'exceptions']+=1
                assert n==6 and w==38 and mode=='unsigned'
                assert all(sorted(line)==[0,2,2,2,2,3] for line in K)
                W=weight(p)
                assert all((W[i,j]>0)==(K[i][j]==2) for i,j in pairs(range(6),2))
                assert len(p[0])==2 and 2*dim(K)==w
                bad.append(p[0])
    assert len(seen)==877
    assert sorted(bad)==[(0,4),(2,3),(2,4),(3,5)]
    print("n  mode     partitions   principal   other  exceptions")
    rows=[]
    for row in sorted({a for a,b in hist}):
        v=tuple(hist[row,t] for t in ('parts','principal','other','exceptions'))
        print(row,*v)
        rows.append(v)
    assert rows == [(52,7,149,0),(191,21,2616,0),(205,35,24065,0),
                    (55,0,78875,0),(30,0,345,0),(15,0,670,4)]
    return rows

def geometry():
    assert len(E)==len(set(E))==15 and len(M)==21
    faces=set(range(7))
    assert min(sum((u in a)^(v in a) for u,v in M) for a in pairs(faces,1))==6
    assert all(sum(v in e for e in M)==6 for v in faces)
    assert min(sum((u in a)^(v in a) for u,v in M) for k in (2,3) for a in pairs(faces,k))==8
    assert all(any(u in a and v in a for u,v in E) for a in pairs(faces,3))
    assert all(conn(a) for a in pairs(faces,4))
    assert min(sum(i in e for e in E) for i in faces)==4
    assert max(sum(u in a and v in a for u,v in M) for a in pairs(faces,3))==5
    masks=[s for r in (1,2,3) for s in pairs(faces,r)]
    assert len(masks)==63 and all(sum(i in s and j in s for s in masks)==6 for i,j in E)
    # Verify the triangle list and dual graph, including its face cycles.
    P={}
    double=M[15:]
    for i,j in pairs(range(10),2):
        a=tuple(sorted(map(int,set(T[i])&set(T[j]))))
        if len(a)!=2: continue
        if a in double:
            h=10+double.index(a)
            P[i,h]=P[j,h]=a
        else:P[i,j]=a
    V=range(16)
    assert len(P)==21
    def connected(g):
        seen={min(min(e) for e in g)}
        while 1:
            newer=seen.union(*(set(e) for e in g if set(e)&seen))
            if seen==newer:return len(seen)
            seen=newer
    assert connected(P)==16
    left={0,1,2,5,9,13,14,15}
    assert all((i in left)^(j in left) for i,j in P)
    neighbors=[{a+b-i for a,b in P if i in (a,b)} for i in V]
    assert [len(x) for x in neighbors]==[3]*10+[2]*6
    for a in faces:
        g={e for e in P if a in P[e]}
        assert len(g)==connected(g)==6 and all(sum(v in e for e in g) in (0,2) for v in V)
    colors=[0]*16
    for _ in V:
        signatures=[(colors[i],tuple(sorted(colors[j] for j in neighbors[i]))) for i in V]
        colors=[signatures.index(s) for s in signatures]
    cells=[tuple(j for j in V if colors[j]==i) for i in sorted(set(colors))]
    assert cells==[(0,3),(1,4),(2,7),(5,8),(6,9),(10,15),(11,14),(12,13)]
    flip=[5,6,2,4,3,0,1]
    tau={k:i+j-k for i,j in cells for k in (i,j)}
    assert all((i in left)^(j in left) for i,j in cells)
    for (i,j),(a,b) in P.items():
        assert P[tuple(sorted((tau[i],tau[j])))]==tuple(sorted((flip[a],flip[b])))
    assert P[5,8]==(0,5) and tuple(sorted((tau[5],tau[8])))==(5,8)
    print("PASS graph, face cuts, mask counts and stable colors")
    return P,neighbors,tau
if __name__=='__main__':
    geometry()
    check_all()
