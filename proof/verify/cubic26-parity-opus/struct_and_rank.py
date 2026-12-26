"""Independent re-implementation (written from the paper text, not from short.py):
 part A: structural facts of sec.1;  part B: rank-profile cost check of sec.3."""
import itertools as I, sys, time
from collections import Counter
assert __debug__
tri=['236','123','014','124','246','015','135','356','056','046']
tri=[frozenset(map(int,t)) for t in tri]
simple=sorted({tuple(sorted(e)) for t in tri for e in I.combinations(t,2)})
dbl=[(0,1),(0,4),(2,3),(2,4),(3,5),(5,6)]
steps=simple+dbl
assert len(simple)==15 and len(steps)==21
# T is the bipyramid: equator 0,4,2,3,5 poles 1,6
eq=[0,4,2,3,5]
want={tuple(sorted((eq[i],eq[(i+1)%5]))) for i in range(5)}|{tuple(sorted((p,x))) for p in(1,6) for x in eq}
assert set(simple)==want
# H itself
H=[];sub=10
for e in simple:
    a,b=[i for i,t in enumerate(tri) if set(e)<=t]
    if e in dbl:
        v=10+dbl.index(e); H+=[(a,v,e),(v,b,e)]
    else: H.append((a,b,e))
assert len(H)==21
deg=Counter(x for a,b,_ in H for x in(a,b)); assert sorted(deg.values())==[2]*6+[3]*10
L={0,1,2,5,9,13,14,15}
assert all((a in L)!=(b in L) for a,b,_ in H)
for f in range(7):
    c=[h for h in H if f in h[2]]; assert len(c)==6
    d=Counter(x for a,b,_ in c for x in(a,b)); assert set(d.values())=={2} and len(d)==6
# girth from H directly by BFS on edge removal
def dist(edges,s,t):
    seen={s:0};q=[s]
    for x in q:
        for a,b in edges:
            for u,v in((a,b),(b,a)):
                if u==x and v not in seen: seen[v]=seen[x]+1;q.append(v)
    return seen.get(t,99)
he=[(a,b) for a,b,_ in H]
girth=min(1+dist(he[:i]+he[i+1:],a,b) for i,(a,b) in enumerate(he)); assert girth==6
# even subgraphs = cuts
cuts=set()
for m in range(64):
    cuts.add(frozenset(i for i,(a,b,e) in enumerate(H) if (m>>e[0]&1)!=(m>>e[1]&1)))
assert len(cuts)==64
for c in cuts:
    d=Counter(x for i in c for x in H[i][:2]); assert all(v%2==0 for v in d.values())
assert 21-16+1==6
sz=lambda s:sum((a in s)!=(b in s) for a,b in steps)
subs=[set(s) for k in range(1,7) for s in I.combinations(range(7),k)]
print('min cut',min(map(sz,subs)),'min cut both sides>=2',min(sz(s) for s in subs if 2<=len(s)<=5))
adj={v:{x for e in simple if v in e for x in e}-{v} for v in range(7)}
def connected(s):
    s=set(s);seen={min(s)};q=list(seen)
    for x in q:
        for y in adj[x]&s-seen: seen.add(y);q.append(y)
    return seen==s
assert all(connected(set(range(7))-set(d)) for k in range(4) for d in I.combinations(range(7),k))
print('alpha',max(k for k in range(1,8) for s in I.combinations(range(7),k) if all(b not in adj[a] for a,b in I.combinations(s,2))),
 'min deg',min(len(adj[v]) for v in adj),'max steps in 3 faces',max(sum(set(e)<=set(s) for e in steps) for s in I.combinations(range(7),3)))
# ---------- part B
def setparts(xs):
    if not xs: yield [];return
    h,t=xs[0],xs[1:]
    for k in range(len(t)+1):
        for r in I.combinations(t,k):
            rest=[x for x in t if x not in r]
            for p in setparts(rest): yield [(h,)+r]+p
def ins(k,x,placed):
    """proved insertion bounds; placed = tuple of already inserted; k distance table"""
    reps=[]
    for p in placed:
        if k[x][p]==0:return 0
        if all(k[p][r]!=0 for r in reps):reps.append(p)
    one=[p for p in reps if k[x][p]==1]; two=[p for p in reps if k[x][p]==2]
    best=6
    if one:
        best=3
        if len(one)>1:best=1
        for y in one:
            rel=[z for z in two if k[y][z]>=2]
            if rel:best=min(best,2)
            for z,w in I.combinations(rel,2):
                if 3 in (k[y][z],k[y][w],k[z][w]):best=min(best,1)
    elif two:
        best={1:5}.get(len(two),4)
        if len(two)>2 and any(k[a][b]>1 for a,b in I.combinations(two,2)):best=3
    return best
def mincost(k):
    n=len(k);best={1<<i:0 for i in range(n)}
    for m in range(1,1<<n):
        if m in best:continue
        best[m]=min(best[m^(1<<x)]+ins(k,x,[p for p in range(n) if p!=x and m>>p&1]) for x in range(n) if m>>x&1)
    return best[(1<<n)-1]
def run():
    tot=Counter();slack=Counter();exc=[]
    memo={}
    for P in setparts(list(range(7))):
        n=len(P)
        if n in(1,7) or not all(connected(c) for c in P):continue
        P.sort(key=len,reverse=True)
        sizes=[len(c) for c in P]
        small=n<=4 or (n==5 and sizes[1]==2)
        where={x:i for i,c in enumerate(P) for x in c}
        W=Counter()
        for a,b in steps:
            i,j=sorted((where[a],where[b]))
            if i!=j:W[i,j]+=1
        prs=sorted(I.combinations(range(n),2),key=lambda e:(e[1],e[0]))
        for bits in I.product((0,1),repeat=n-1):
            bits=(0,)+bits
            if any(bits) and not small:continue
            k=[[0]*n for _ in range(n)]
            def rec(t,w):
                if t==len(prs):
                    yield w;return
                i,j=prs[t]
                dom=((1,3) if bits[i]!=bits[j] else (2,)) if W[i,j] else (0,1,2,3)
                for z in dom:
                    if all(abs(k[i][m]-k[j][m])<=z<=k[i][m]+k[j][m] for m in range(i)):
                        k[i][j]=k[j][i]=z
                        yield from rec(t+1,w+z*W[i,j])
            for w in rec(0,0):
                prin=all(k[i][j]==bits[i]+bits[j] for i,j in prs) and not any(b and s>1 for b,s in zip(bits,sizes))
                tot[n]+=1
                if prin:
                    assert w==6*sum(bits);tot['principal']+=1;continue
                if w>12*(n-1):continue
                key=tuple(k[i][j] for i,j in prs)
                if key not in memo: memo[key]=mincost(k)
                g=w-2*memo[key]
                slack[n,g]+=1
                if g<=0: exc.append((P[:],bits,dict(zip(prs,key)),w,memo[key]))
    print('profiles',dict(tot));print('slack w-2cost',{k:v for k,v in sorted(slack.items()) if k[1]<=2})
    for x in exc:print('EXC',x)
t=time.time();run();print('sec',time.time()-t)
# identify the exceptional profiles with the octahedron of the paper
def exc_check():
    n=0
    for d in dbl:
        c=[d]+[(x,) for x in range(7) if x not in d]
        non=[(i,j) for i,j in I.combinations(range(6),2) if not any((min(a,b),max(a,b)) in simple for a in c[i] for b in c[j])]
        n+=len(non)==3 and len({x for e in non for x in e})==6
        print('contract',d,'nonadjacent quotient pairs',non)
    print('doubled edges giving K222:',n)
exc_check()
