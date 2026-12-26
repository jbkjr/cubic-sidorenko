"""Independent rank census for section 3 (does not import count.py). Works on seven-face difference patterns."""
from itertools import combinations as co, product
from functools import lru_cache
from collections import Counter
eq=[0,4,2,3,5]
simple=[tuple(sorted((eq[i],eq[(i+1)%5]))) for i in range(5)]+[tuple(sorted((p,e))) for p in (1,6) for e in eq]
M=simple+[(0,1),(0,4),(2,3),(2,4),(3,5),(5,6)]
def cost(rx,D):
    """rx: ranks from the new matrix to distinct parents; D: parent distance function on indices. Writeup's bullets."""
    n=len(rx)
    if 0 in rx:return 0
    best=6
    one=[i for i in range(n) if rx[i]==1];two=[i for i in range(n) if rx[i]==2]
    if one:best=3
    if len(one)>1:best=1
    for y in one:
        g=[z for z in two if D(y,z)>=2]
        if g:best=min(best,2)
        for z,t in co(g,2):
            if 3 in (D(y,z),D(y,t),D(z,t)):best=min(best,1)
    if two:best=min(best,5)
    if len(two)>1:best=min(best,4)
    for t in co(two,3):
        if any(D(a,b)>=2 for a,b in co(t,2)):best=min(best,3)
    return best
def order_cost(K):
    n=len(K)
    @lru_cache(None)
    def d(m):
        if m&(m-1)==0:return 0
        r=99
        for x in range(n):
            if m>>x&1:
                P=[]
                for u in range(n):
                    if u!=x and m>>u&1 and all(K[u][p] for p in P):P.append(u)
                r=min(r,d(m^(1<<x))+cost([K[x][u] for u in P],lambda a,b:K[P[a]][P[b]]))
        return r
    return d((1<<n)-1)
def parts():
    # connected partitions = components after contracting a subset of the 15 simple edges
    out=set()
    for m in range(1<<15):
        p=list(range(7))
        for k,(a,b) in enumerate(simple):
            if m>>k&1 and p[a]!=p[b]:
                o,w=p[a],p[b];p=[w if t==o else t for t in p]
        out.add(frozenset(frozenset(i for i in range(7) if p[i]==t) for t in set(p)))
    return out
def main():
    res=Counter();exc=[];worst=Counter()
    for q in parts():
        n=len(q)
        if n in(1,7):continue
        B=sorted(q,key=lambda b:(-len(b),sorted(b)));idx={f:i for i,b in enumerate(B) for f in b}
        W=Counter(tuple(sorted((idx[a],idx[b]))) for a,b in M if idx[a]!=idx[b])
        small=n<=4 or (n==5 and sorted(map(len,B))==[1,1,1,2,2])
        E=list(co(range(n),2))
        for bits in (product((0,1),repeat=n-1) if small else [(0,)*(n-1)]):
            b=(0,)+tuple(bits);K=[[0]*n for _ in range(n)]
            def rec(t):
                if t==len(E):
                    w=sum(K[i][j]*W[i,j] for i,j in E)
                    pr=all(not(b[i] and len(B[i])>1) for i in range(n)) and all(K[i][j]==b[i]+b[j] for i,j in E)
                    if pr:res[n,small,'pr']+=1;return
                    res[n,small,'np']+=1;x=2*order_cost(K)-w;worst[n,small]=max(worst.get((n,small),-99),x)
                    if x>=0:exc.append((n,x,[sorted(c) for c in B if len(c)>1],sorted(map(tuple,K))))
                    return
                i,j=E[t]
                for r in ((0,1,2,3) if (i,j) not in W else (1,3) if b[i]!=b[j] else (2,)):
                    if all(K[i][k]<=r+K[k][j] and K[k][j]<=r+K[i][k] and r<=K[i][k]+K[k][j] for k in range(i)):
                        K[i][j]=K[j][i]=r;rec(t+1);K[i][j]=K[j][i]=0
            rec(0)
    print(sorted(res.items()));print('max 2d-w by row',sorted(worst.items()));print('exceptions',exc)
    assert len(exc)==4 and all(e[0]==6 and e[1]==0 for e in exc)
if __name__=='__main__':main()
