"""Finite stress test of section 7. No density or asymptotic claims.

Take m=n=1 and the indicated fixed proper coloring. Enumerate all 20,736
choices of the twelve matchings. For each initial graph try the deterministic
switches in the paper, count squares exactly and test the invariants. The proof
only needs distant partners for n sufficiently large. This experiment is
independent of the proof of the probabilistic estimates.
"""
from itertools import combinations, permutations, product
from collections import Counter

if not __debug__:
    raise ValueError('Enable assertions')
colors = (
    [(0,4),(1,12),(2,3),(5,6),(9,11),(14,7),(15,8)],
    [(0,7),(1,6),(2,10),(5,8),(9,4),(13,3)],
    [(0,12),(1,3),(2,11),(5,10),(9,8),(13,4),(14,6),(15,7)],
)
left={0,1,2,5,9,13,14,15,16}
right=set(range(18))-left
assert all(len(set(col))==len({x for x,y in col})==len({y for x,y in col})==len(col)
           for col in colors)
edges=set().union(*colors)
assert len(edges)==21
triangles=['236','123','014','124','246','015','135','356','056','046']
doubled=['01','04','23','24','35','56']
expected=set()
for i,j in combinations(range(10),2):
    e=''.join(sorted(set(triangles[i])&set(triangles[j])))
    if len(e)==2:
        if e in doubled:
            k=10+doubled.index(e)
            expected.update([(i,k),(j,k)])
        else:
            expected.add((i,j))
assert expected=={tuple(sorted(e)) for e in edges}
assert all(x in left and y in right for x,y in edges)
L=sorted(x+18*g for x in left for g in range(4))
R={y+18*g for y in right for g in range(4)}
seed={(x+18*g,y+18*g) for x,y in edges for g in range(4)}
assert len(seed)==84
# Explicit 6-cycle surrounding face 0 retained in every graph.
cycle=[2,10,5,8,9,11]
assert all((min(x,y),max(x,y)) in expected for x,y in zip(cycle,cycle[1:]+cycle[:1]))
choices=[]
for g in range(4):
    for i,col in enumerate(colors,1):
        xs=sorted(left-{x for x,y in col})
        ys=sorted(right-{y for x,y in col})
        assert len(xs)==len(ys)==[2,3,1][i-1]
        choices.append([tuple((18*g+x,18*((g+i)%4)+y) for x,y in zip(xs,order))
                        for order in permutations(ys)])

def neighbors(free):
    # Every endpoint has degree three, no duplicate or seed collisions.
    graph=[set() for _ in range(72)]
    assert len(free)==24 and not (seed & free)
    for x,y in seed|free:
        assert x in L and y in R
        graph[x].add(y)
        graph[y].add(x)
    assert all(len(a)==3 for a in graph)
    return graph

def squares(graph, left_part=L):
    # Each 4-cycle contains a pair of right vertices sharing two left neighbors.
    seen={}
    out=[]
    for x in left_part:
        for y,z in combinations(sorted(graph[x]),2):
            for w in seen.setdefault((y,z),[]):
                out.append({(x,y),(x,z),(w,y),(w,z)})
            seen[y,z].append(x)
    return out

def components(graph):
    unseen=set(range(len(graph)))
    cc=[]
    while unseen:
        part={min(unseen)}
        todo=list(part)
        while todo:
            v=todo.pop()
            for u in graph[v]-part:
                part.add(u)
                todo.append(u)
        cc.append(part)
        unseen-=part
    return cc

def exchange(free,e,h):
    u,v=e
    x,y=h
    assert len({u,v,x,y})==4
    assert e in free and h in free
    return (free-{e,h})|{(u,y),(x,v)}

def test(free):
    graph=neighbors(free)
    sq=squares(graph)
    before=(len(sq),len(components(graph)))
    edits=merges=0
    while sq:
        e=min(sq[0]&free)
        near=set(e)
        for _ in range(4):
            near.update(set().union(*(graph[x] for x in near)))
        h=next((f for f in sorted(free) if near.isdisjoint(f)),None)
        if h is None:
            return before,None
        free=exchange(free,e,h)
        graph=neighbors(free)
        old=sq
        sq=squares(graph)
        assert len(sq)<len(old) and all(a in old for a in sq)
        edits+=1
    cc=components(graph)
    while len(cc)>1:
        e,h=(min(f for f in free if f[0] in c) for c in cc[:2])
        free=exchange(free,e,h)
        graph=neighbors(free)
        assert not squares(graph)
        old=cc
        cc=components(graph)
        assert len(cc)==len(old)-1
        merges+=1
    assert edits<=before[0] and merges<=before[1]-1+2*edits
    # Force the separate joining step. Two disjoint clones are also
    # admissible completions at m=1, n=2 prior to any square switches.
    # Use corresponding nonseed edges and check every retained seed edge.
    joined=[a.copy() for a in graph]+[{x+72 for x in a} for a in graph]
    u,v=min(free)
    assert len(components(joined))==2
    for a,b in ((u,v),(u+72,v+72)):
        joined[a].remove(b)
        joined[b].remove(a)
    assert len(components(joined))==2
    for a,b in ((u,v+72),(u+72,v)):
        assert b not in joined[a] and a not in joined[b]
        joined[a].add(b)
        joined[b].add(a)
    assert all(len(a)==3 for a in joined)
    assert len(components(joined))==1
    assert all(y in joined[x] and y+72 in joined[x+72] for x,y in seed)
    assert not squares(joined,L+[x+72 for x in L])
    return before,(edits,merges)

if __name__=='__main__':
    pairs=Counter()
    controls=set()
    for matches in product(*choices):
        free=set().union(*matches)
        before,result=test(free)
        pairs[before,result]+=1
        if 'collision' not in controls:
            for a,b in combinations(sorted(free),2):
                if len(set(a+b))!=4:continue
                defect=exchange(free,a,b)
                if len(defect)<24 or not defect.isdisjoint(seed):
                    try:neighbors(defect)
                    except AssertionError:controls.add('collision')
                    else:raise AssertionError('failed to detect repeated edge')
                    break
        if 'square' not in controls and not before[0]:
            for a,b in combinations(sorted(free),2):
                if len(set(a+b))!=4:continue
                defect=exchange(free,a,b)
                if len(defect)<24 or not defect.isdisjoint(seed):continue
                if squares(neighbors(defect)):
                    controls.add('square')
                    break
    assert sum(pairs.values())==20736
    assert pairs=={((0,1),(0,0)):10128,((1,1),(1,0)):7232,((2,1),(1,0)):432,
                   ((2,1),(2,0)):2192,((3,1),(2,0)):304,((3,1),(3,0)):240,
                   ((4,1),(3,0)):192,((6,2),(4,0)):16}
    assert controls=={'collision','square'}
    print("PASS 20736 completions and a separate two-copy join on each")
    print('Initial (squares,components) -> (square switches,merges) : counts')
    for entry,w in sorted(pairs.items(),key=str):
        print(entry,w)
    print('Controls removing separation:', sorted(controls))
    print('No distant partner:',sum(n for (s,r),n in pairs.items() if r is None))
