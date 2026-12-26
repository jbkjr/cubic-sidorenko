"""Independent clean-room verification and adversarial check of writeup/cubic-parity.md."""
from collections import Counter, deque
from itertools import combinations, product
from functools import lru_cache
import cmath
import math
import random

# ============================================================================
# 1. GEOMETRY & PLANAR DUALITY (Section 1)
# ============================================================================
def verify_geometry():
    print("=== [1] GEOMETRY & PLANAR DUALITY ===")
    T_strs = ['236','123','014','124','246','015','135','356','056','046']
    tris = [tuple(sorted(int(c) for c in s)) for s in T_strs]
    assert len(tris) == 10 and len(set(tris)) == 10

    # Check pentagonal bipyramid: equator 0-4-2-3-5-0, poles 1, 6
    eq = [0, 4, 2, 3, 5]
    expected_tris = set()
    for pole in (1, 6):
        for i in range(5):
            a, b = eq[i], eq[(i + 1) % 5]
            expected_tris.add(tuple(sorted((pole, a, b))))
    assert set(tris) == expected_tris, "Triangle list does not match pentagonal bipyramid!"

    # Edges of T and check each edge belongs to exactly 2 triangles
    edge_to_tris = {}
    for idx, t in enumerate(tris):
        for e in combinations(t, 2):
            edge_to_tris.setdefault(e, []).append(idx)
    assert len(edge_to_tris) == 15
    assert all(len(v) == 2 for v in edge_to_tris.values())

    # Check planar triangulation (sphere: V=7, E=15, F=10, V-E+F=2, link of each vertex is a cycle)
    T_adj = {v: set() for v in range(7)}
    for u, v in edge_to_tris:
        T_adj[u].add(v)
        T_adj[v].add(u)
    assert sorted(len(T_adj[v]) for v in range(7)) == [4, 4, 4, 4, 4, 5, 5]

    # Build H: dual of T, subdividing edges dual to 01, 04, 23, 24, 35, 56 with 10..15
    subdiv_edges = [(0,1), (0,4), (2,3), (2,4), (3,5), (5,6)]
    H_edges = {}  # (u, v) sorted -> face pair (a, b)
    for e, (t1, t2) in edge_to_tris.items():
        if e in subdiv_edges:
            mid = 10 + subdiv_edges.index(e)
            H_edges[tuple(sorted((t1, mid)))] = e
            H_edges[tuple(sorted((t2, mid)))] = e
        else:
            H_edges[tuple(sorted((t1, t2)))] = e
    assert len(H_edges) == 21
    H_adj = {v: set() for v in range(16)}
    for u, v in H_edges:
        H_adj[u].add(v)
        H_adj[v].add(u)
    degs = [len(H_adj[v]) for v in range(16)]
    assert degs == [3]*10 + [2]*6

    # Check connectivity and bipartition
    L_claimed = {0, 1, 2, 5, 9, 13, 14, 15}
    R_claimed = {3, 4, 6, 7, 8, 10, 11, 12}
    assert L_claimed | R_claimed == set(range(16)) and not (L_claimed & R_claimed)
    assert all((u in L_claimed) != (v in L_claimed) for u, v in H_edges)

    # BFS for connectivity and ACTUAL girth of H
    def shortest_cycle_len():
        best = 999
        for s in range(16):
            dist = {s: 0}
            parent = {s: -1}
            q = deque([s])
            while q:
                u = q.popleft()
                for w in H_adj[u]:
                    if w not in dist:
                        dist[w] = dist[u] + 1
                        parent[w] = u
                        q.append(w)
                    elif parent[u] != w:
                        best = min(best, dist[u] + dist[w] + 1)
        return best

    girth = shortest_cycle_len()
    assert girth == 6, f"Expected girth 6, got {girth}"

    # Enumerate ALL simple 6-cycles in H
    six_cycles = set()
    for start in range(16):
        stack = [(start, [start])]
        while stack:
            u, path = stack.pop()
            if len(path) == 6:
                if start in H_adj[u]:
                    # canonicalize cycle
                    cyc_edges = frozenset(tuple(sorted((path[i], path[(i+1)%6]))) for i in range(6))
                    six_cycles.add(cyc_edges)
                continue
            for w in H_adj[u]:
                if w > start and w not in path:
                    stack.append((w, path + [w]))
    face_cycles = {f: frozenset(e for e, fp in H_edges.items() if f in fp) for f in range(7)}
    for f, fc in face_cycles.items():
        assert len(fc) == 6 and fc in six_cycles, f"Face {f} is not a simple 6-cycle!"
    print(f"  H: 16 vertices (10 deg-3, 6 deg-2), 21 edges, bipartite, girth={girth}.")
    print(f"  Total simple 6-cycles in H: {len(six_cycles)} (the 7 faces are all 6-cycles: {set(face_cycles.values()) == six_cycles}).")

    # Check dual multigraph T' properties
    T_prime = list(edge_to_tris.keys()) + subdiv_edges
    assert len(T_prime) == 21
    # Cut sizes
    cuts_by_size = {}
    for r in range(1, 4):
        min_c = min(sum((u in S) != (v in S) for u, v in T_prime) for S in combinations(range(7), r))
        cuts_by_size[r] = min_c
    assert cuts_by_size[1] == 6 and min(cuts_by_size[2], cuts_by_size[3]) == 8
    # Independence number of T
    alpha = max(r for r in range(1, 8) if any(all(v not in T_adj[u] for u, v in combinations(S, 2)) for S in combinations(range(7), r)))
    assert alpha == 2
    # Connectivity of T after deleting <= 3 vertices
    for r in range(1, 4):
        for rem in combinations(range(7), r):
            rem_s = set(rem)
            verts = [v for v in range(7) if v not in rem_s]
            vis = {verts[0]}
            q = deque([verts[0]])
            while q:
                u = q.popleft()
                for w in T_adj[u]:
                    if w not in rem_s and w not in vis:
                        vis.add(w)
                        q.append(w)
            assert len(vis) == len(verts), f"Deleting {rem} disconnects T!"
    # Max edges in T' induced by 3 vertices
    max_ind_3 = max(sum(u in S and v in S for u, v in T_prime) for S in combinations(range(7), 3))
    assert max_ind_3 == 5
    # Verify (5,8) is an edge of H
    assert (5, 8) in H_edges and H_edges[(5, 8)] == (0, 5)
    print(f"  T': min cuts by side size = {cuts_by_size}, alpha(T)={alpha}, 4-connected=True, max_ind_3={max_ind_3}.")
    print(f"  Edge (5,8) in H has face pair {H_edges[(5,8)]}.")
    return T_adj, T_prime, H_edges, H_adj, L_claimed, R_claimed

# ============================================================================
# 2. SECTION 2 & SECTION 6 EXACT CHECK ON Sym_3(F_5)
# ============================================================================
def verify_sym3_f5():
    print("\n=== [2] EXACT CHECK ON Sym_3(F_5) (q=5, |G|=15625) ===")
    q = 5
    # Quadratic character chi on F_5: squares are {1, 4} -> +1, nonsquares {2, 3} -> -1
    chi = {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}
    assert chi[(-1) % q] == 1  # -1 = 4 is a square

    # Find additive character psi(x) = exp(2 pi i a x / 5) with Gauss sum +sqrt(5)
    for a in range(1, q):
        gsum = sum(cmath.exp(2j * math.pi * a * (x * x % q) / q) for x in range(q))
        if abs(gsum - math.sqrt(q)) < 1e-10:
            a_psi = a
            break
    print(f"  Additive char a={a_psi} gives Gauss sum = +sqrt(5) exactly.")

    # Represent symmetric 3x3 matrix as 6-tuple (m00, m11, m22, m01, m02, m12) in F_5^6
    # Build L_+ (c=1) and L_- (c=2)
    # Count # {v in F_5^3 : c v v^t = M}
    cnt_plus = Counter()
    cnt_minus = Counter()
    for v0, v1, v2 in product(range(q), repeat=3):
        m = ((v0*v0)%q, (v1*v1)%q, (v2*v2)%q, (v0*v1)%q, (v0*v2)%q, (v1*v2)%q)
        cnt_plus[m] += 1
        m2 = tuple((2*x)%q for x in m)
        cnt_minus[m2] += 1

    # Density wrt uniform prob measure on G: L_xi(M) = q^6 * q^{-3} * cnt = q^3 * cnt
    # Check evenness
    for m, c in cnt_plus.items():
        neg_m = tuple((-x)%q for x in m)
        assert cnt_plus[neg_m] == c
    for m, c in cnt_minus.items():
        neg_m = tuple((-x)%q for x in m)
        assert cnt_minus[neg_m] == c

    # Check S_1 size and translate intersection bound |S_1 cap (a + S_1)| <= q + 1 = 6
    S1 = {m for m in (set(cnt_plus) | set(cnt_minus)) if m != (0,0,0,0,0,0)}
    assert len(S1) == q**3 - 1 == 124
    diff_counts = Counter()
    S1_list = list(S1)
    for m1 in S1_list:
        for m2 in S1_list:
            if m1 != m2:
                d = tuple((m1[k] - m2[k]) % q for k in range(6))
                diff_counts[d] += 1
    max_inter = max(diff_counts.values())
    assert max_inter <= q + 1, f"Translate intersection {max_inter} > q+1!"
    print(f"  |S_1| = {len(S1)} (= q^3 - 1). Max |(a+S_1) cap (b+S_1)| for a!=b is {max_inter} (<= q+1 = 6).")

    # Compute rank and determinant character d(Y) for any Y in Sym_3(F_5)
    inv5 = {1: 1, 2: 3, 3: 2, 4: 4}
    def rank_and_d(m):
        # Diagonalize symmetric 3x3 matrix over F_5 by congruence
        A = [[m[0], m[3], m[4]],
             [m[3], m[1], m[5]],
             [m[4], m[5], m[2]]]
        # Congruence diagonalization (char != 2)
        diag = []
        idx = 0
        for step in range(3):
            # Find a nonzero diagonal entry from step..2
            piv = None
            for i in range(step, 3):
                if A[i][i] != 0:
                    piv = i
                    break
            if piv is None:
                # Look for nonzero off-diagonal entry (i,j) with step <= i < j < 3
                found = None
                for i in range(step, 3):
                    for j in range(i+1, 3):
                        if A[i][j] != 0:
                            found = (i, j)
                            break
                    if found:
                        break
                if found is None:
                    break
                i, j = found
                # Replace row/col i by (row i + row j) -> new A[i][i] = 2 A[i][j] != 0
                for k in range(3):
                    A[i][k] = (A[i][k] + A[j][k]) % q
                for k in range(3):
                    A[k][i] = (A[k][i] + A[k][j]) % q
                piv = i
            # Swap step and piv
            if piv != step:
                A[step], A[piv] = A[piv], A[step]
                for k in range(3):
                    A[k][step], A[k][piv] = A[k][piv], A[k][step]
            dval = A[step][step]
            diag.append(dval)
            inv_d = inv5[dval]
            for i in range(step+1, 3):
                if A[i][step] != 0:
                    fac = (A[i][step] * inv_d) % q
                    for k in range(step, 3):
                        A[i][k] = (A[i][k] - fac * A[step][k]) % q
                    for k in range(step, 3):
                        A[k][i] = (A[k][i] - fac * A[k][step]) % q
        r = len(diag)
        dchar = 1
        for x in diag:
            dchar *= chi[x]
        return r, dchar

    # Check exact Fourier transform formula on ALL 15,625 matrices Y!
    # Note: hat{L}_xi(Y) = E_{v in F_5^3} [psi(c_xi v^t Y v)]
    # Precompute v^t Y v via 6D DFT? Even faster: sum over 125 vectors v for each of 15,625 Y?
    # Wait: 15625 * 125 = 1.95M ops — takes ~0.5s in Python if we use 6D radix-5 FFT!
    # Let's do a direct 6D DFT on the 5x5x5x5x5x5 array (15625 * 6 * 5 = 468k ops -> 0.05s!)
    omega = [cmath.exp(2j * math.pi * a_psi * k / q) for k in range(q)]
    # Trace pairing: tr(XY) = x0 y0 + x1 y1 + x2 y2 + 2 x3 y3 + 2 x4 y4 + 2 x5 y5
    def dft6(cnt_dict, c_scale=1):
        # Put density / q^6 = prob mass = cnt / q^3 into array of size 5^6
        arr = [0j] * (q**6)
        for m, c in cnt_dict.items():
            idx = ((((m[0]*q + m[1])*q + m[2])*q + m[3])*q + m[4])*q + m[5]
            arr[idx] = c / (q**3)
        # 6 axes with multipliers [1, 1, 1, 2, 2, 2]
        mults = [1, 1, 1, 2, 2, 2]
        stride = q**5
        for axis in range(6):
            mult = mults[axis]
            new_arr = [0j] * (q**6)
            step = stride
            block = stride * q
            for base in range(0, q**6, block):
                for off in range(step):
                    vals = [arr[base + off + k*step] for k in range(q)]
                    for y in range(q):
                        s = 0j
                        for x in range(q):
                            s += vals[x] * omega[(mult * x * y) % q]
                        new_arr[base + off + y*step] = s
            arr = new_arr
            stride //= q
        return arr

    hat_plus = dft6(cnt_plus)
    hat_minus = dft6(cnt_minus)

    max_err = 0.0
    rank_hist = Counter()
    for idx in range(q**6):
        tmp = idx
        m = [0]*6
        for k in range(5, -1, -1):
            m[k] = tmp % q
            tmp //= q
        r, dc = rank_and_d(m)
        rank_hist[r] += 1
        exp_plus = (1**r) * dc * (q ** (-r / 2.0))
        exp_minus = ((-1)**r) * dc * (q ** (-r / 2.0))
        max_err = max(max_err, abs(hat_plus[idx] - exp_plus), abs(hat_minus[idx] - exp_minus))
    assert max_err < 1e-11, f"Fourier mismatch: {max_err}"
    print(f"  Verified hat(L_+) and hat(L_-) on ALL {q**6} matrices of Sym_3(F_5): max_err = {max_err:.2e}.")
    print(f"  Rank counts in Sym_3(F_5): {dict(sorted(rank_hist.items()))}")

    # Also check translate intersection by rank of difference
    by_rank = Counter()
    for d, cnt in diff_counts.items():
        r, _ = rank_and_d(d)
        by_rank[r] = max(by_rank[r], cnt)
    print(f"  Max |(a+S_1) cap (b+S_1)| by rank(a-b): {dict(sorted(by_rank.items()))}")
    assert by_rank[1] == q - 2 and by_rank[2] == q + 1 and by_rank.get(3, 0) == 0

# ============================================================================
# 3. INDEPENDENT PARTITION & INSERTION-COST VERIFIER (Section 3)
# ============================================================================
def verify_section3_independent(T_adj, T_prime):
    print("\n=== [3] INDEPENDENT PARTITION & INSERTION-COST CHECK (Section 3) ===")
    # Generate all 877 set partitions via restricted growth strings (independent of count.py)
    def rgs(n):
        if n == 0:
            yield ()
            return
        for prefix in rgs(n - 1):
            m = (max(prefix) + 1) if prefix else 0
            for v in range(m + 1):
                yield prefix + (v,)

    all_parts = []
    for code in rgs(7):
        k = max(code) + 1
        blocks = [[] for _ in range(k)]
        for v, b in enumerate(code):
            blocks[b].append(v)
        all_parts.append(tuple(tuple(b) for b in blocks))
    assert len(all_parts) == 877

    def is_connected(block):
        s = set(block)
        vis = {block[0]}
        q = deque([block[0]])
        while q:
            u = q.popleft()
            for w in T_adj[u]:
                if w in s and w not in vis:
                    vis.add(w)
                    q.append(w)
        return len(vis) == len(s)

    conn_parts = [tuple(sorted(p, key=lambda b: (-len(b), b))) for p in all_parts if all(is_connected(b) for b in p)]
    print(f"  Total partitions: {len(all_parts)}; connected partitions of T: {len(conn_parts)}.")

    # Verify smallness inheritance and <= 3 singletons for small partitions
    def is_small_part(p):
        n = len(p)
        return n <= 4 or (n == 5 and sorted(len(b) for b in p) == [1, 1, 1, 2, 2])

    for p in conn_parts:
        if len(p) in (1, 7):
            continue
        if is_small_part(p):
            singletons = sum(1 for b in p if len(b) == 1)
            assert singletons <= 3
            # Check every coarsening by merging two blocks is also small
            for i, j in combinations(range(len(p)), 2):
                merged = tuple(sorted([p[i] + p[j]] + [p[k] for k in range(len(p)) if k not in (i, j)], key=lambda b: (-len(b), b)))
                assert is_small_part(merged)

    # Independent insertion cost strictly from §3 lines 69-71
    def insert_cost(K, x, placed):
        # Deduplicate placed by rank 0
        uniq = []
        for u in placed:
            if all(K[u][v] > 0 for v in uniq):
                uniq.append(u)
        # Equal to a parent
        for u in uniq:
            if K[x][u] == 0:
                return 0
        r1 = [u for u in uniq if K[x][u] == 1]
        r2 = [u for u in uniq if K[x][u] == 2]
        if len(r1) >= 2:
            return 1
        if len(r1) == 1:
            y = r1[0]
            far_r2 = [u for u in r2 if K[y][u] >= 2]
            for u, v in combinations(far_r2, 2):
                if K[y][u] == 3 or K[y][v] == 3 or K[u][v] == 3:
                    return 1
            if far_r2:
                return 2
            return 3
        # No rank-1 parents
        if len(r2) >= 3:
            if any(K[u][v] >= 2 for u, v in combinations(r2, 2)):
                return 3
        if len(r2) >= 2:
            return 4
        if len(r2) == 1:
            return 5
        return 6

    # Minimum cost over ALL insertion orders (anchored at any starting vertex -> cost 0 for 1st vertex)
    def min_order_cost(K):
        m = len(K)
        # Bitmask DP over subsets of placed vertices
        INF = 10**9
        dp = [INF] * (1 << m)
        for v in range(m):
            dp[1 << v] = 0
        for mask in range(1, 1 << m):
            if dp[mask] == INF:
                continue
            placed = [i for i in range(m) if (mask >> i) & 1]
            for nxt in range(m):
                if not ((mask >> nxt) & 1):
                    c = dp[mask] + insert_cost(K, nxt, placed)
                    nmask = mask | (1 << nxt)
                    if c < dp[nmask]:
                        dp[nmask] = c
        return dp[(1 << m) - 1]

    # Check ALL partitions n=2..6
    stats = Counter()
    exceptions = []
    principal_single_unmarked_ok = True
    for p in conn_parts:
        n = len(p)
        if n in (1, 7):
            continue
        # Edge multiplicities between parts
        part_of = {}
        for i, b in enumerate(p):
            for v in b:
                part_of[v] = i
        W = Counter()
        for u, v in T_prime:
            a, b = part_of[u], part_of[v]
            if a != b:
                if a > b:
                    a, b = b, a
                W[(a, b)] += 1

        mode = 'cut' if is_small_part(p) else 'unsigned'
        stats[(n, mode, 'parts')] += 1
        pairs_list = list(combinations(range(n), 2))
        cuts = [(0,)*n] if mode == 'unsigned' else [(0,) + bits for bits in product((0, 1), repeat=n-1)]

        for c in cuts:
            domains = []
            for a, b in pairs_list:
                if W[(a, b)] == 0:
                    domains.append((0, 1, 2, 3))
                elif c[a] != c[b]:
                    domains.append((1, 3))
                else:
                    domains.append((2,))
            for vals in product(*domains):
                K = [[0]*n for _ in range(n)]
                for (a, b), val in zip(pairs_list, vals):
                    K[a][b] = K[b][a] = val
                # Triangle inequality check
                tri_ok = True
                for i in range(n):
                    for j in range(i+1, n):
                        kij = K[i][j]
                        for l in range(j+1, n):
                            kil = K[i][l]
                            kjl = K[j][l]
                            if kij > kil + kjl or kil > kij + kjl or kjl > kij + kil:
                                tri_ok = False
                                break
                        if not tri_ok:
                            break
                    if not tri_ok:
                        break
                if not tri_ok:
                    continue

                is_principal = (
                    all(not (c[i] == 1 and len(p[i]) > 1) for i in range(n))
                    and all(K[a][b] == c[a] + c[b] for a, b in pairs_list)
                )
                if is_principal:
                    stats[(n, mode, 'principal')] += 1
                    # Verify our structural theorem: principal ALWAYS has exactly 1 unmarked part!
                    if sum(c) != n - 1:
                        principal_single_unmarked_ok = False
                    continue

                stats[(n, mode, 'other')] += 1
                w = sum(K[a][b] * W[(a, b)] for a, b in pairs_list)
                d = min_order_cost(K)
                if 2 * d >= w:
                    stats[(n, mode, 'exceptions')] += 1
                    exceptions.append((p, mode, c, K, w, d))

    assert principal_single_unmarked_ok, "Found a principal profile with >1 unmarked part!"
    print("  Verified EVERY principal profile has exactly 1 unmarked part (T \\ C).")
    print("  Summary table (independent):")
    for n, mode in sorted({(k[0], k[1]) for k in stats}):
        print(f"    n={n} {mode:8s}: parts={stats[(n,mode,'parts')]:3d}, principal={stats[(n,mode,'principal')]:2d}, other={stats[(n,mode,'other')]:6d}, exceptions={stats[(n,mode,'exceptions')]}")
    print(f"  Total exceptions: {len(exceptions)}")
    for p, mode, c, K, w, d in exceptions:
        print(f"    Exception: p[0]={p[0]}, mode={mode}, w={w}, dim={d}, row_sorted={sorted(K[0])}")
    assert len(exceptions) == 4
    assert sorted(ex[0][0] for ex in exceptions) == [(0,4), (2,3), (2,4), (3,5)]

    # Diagnostic: check WHY large sets were excluded from 'cut' mode!
    large_cut_ex = 0
    for p in conn_parts:
        n = len(p)
        if n in (1, 7) or is_small_part(p):
            continue
        part_of = {v: i for i, b in enumerate(p) for v in b}
        W = Counter()
        for u, v in T_prime:
            a, b = part_of[u], part_of[v]
            if a != b:
                W[(min(a,b), max(a,b))] += 1
        pairs_list = list(combinations(range(n), 2))
        # Check just one nonzero cut on (3,1,1,1,1) with 4 singletons marked (C of size 4!)
        if n == 5:
            c = (0, 1, 1, 1, 1)
            K = [[0]*5 for _ in range(5)]
            for a, b in pairs_list:
                K[a][b] = K[b][a] = c[a] + c[b]
            w = sum(K[a][b] * W[(a,b)] for a,b in pairs_list)
            d = min_order_cost(K)
            if 2*d >= w:
                large_cut_ex += 1
    print(f"  Diagnostic: on large (3,1,1,1,1) partitions, 4-marked-singleton cut gives >=w/2 in {large_cut_ex} cases (confirming why Eq. (2) is restricted to small A).")

# ============================================================================
# 4. SECTION 4 CANCELLATION LEMMA FUZZ TEST + DESIGNATED CHECK
# ============================================================================
def verify_section4(H_edges, T_prime):
    print("\n=== [4] SECTION 4 CANCELLATION LEMMA CHECK ===")
    edges_list = list(H_edges.keys())
    face_pairs = [H_edges[e] for e in edges_list]

    # Check designated assignment: only B = empty or B = all 21 has all B_i even!
    # Represent each edge as a bitmask of its 2 vertices in H (mod 2)
    # Wait: even simpler, check all 2^21? No, solve linear system over F_2!
    # Wait: for each face i, A_i is a 6-cycle, so B_i subset A_i is even iff B_i = empty or A_i.
    # Let's verify by F_2 Gaussian elimination on the incidence matrix of all (v, i) pairs!
    rows = []
    for i in range(7):
        for v in range(16):
            mask = 0
            for idx, (e, fp) in enumerate(zip(edges_list, face_pairs)):
                if i in fp and v in e:
                    mask |= (1 << idx)
            if mask:
                rows.append(mask)
    # Compute rank over F_2
    basis = []
    for r in rows:
        for b in basis:
            if r ^ b < r:
                r ^= b
        if r:
            basis.append(r)
            basis.sort(reverse=True)
    nullity = 21 - len(basis)
    assert nullity == 1, f"Expected nullity 1 (only empty and full B), got {nullity}!"
    print(f"  Designated assignment F_2 even-parity system: rank={len(basis)}/21, nullity={nullity} (ONLY B=empty and B=H!).")

    # Check coordinate mask counts
    masks = [frozenset(s) for r in (1, 2, 3) for s in combinations(range(7), r)]
    assert len(masks) == 63
    for e, fp in H_edges.items():
        s_fp = frozenset(fp)
        cnt_I = sum(1 for S in masks if s_fp.issubset(S))
        cnt_O = sum(1 for S in masks if len(s_fp & S) == 1)
        cnt_0 = sum(1 for S in masks if len(s_fp & S) == 0)
        assert (cnt_I, cnt_O, cnt_0) == (6, 32, 25)
    print(f"  All 21 steps have (|I_e|, |O_e|, |disjoint|) = (6, 32, 25), total 21*6 = 126 internal factors.")

# ============================================================================
# 5. SECTION 5 TYPE SEPARATION, 1-WL, HOMOMORPHISMS, AND FACTOR-OF-2 BUG CHECK
# ============================================================================
def verify_section5(H_edges, H_adj, L_set, R_set):
    print("\n=== [5] SECTION 5: 1-WL, HOMOMORPHISMS, AND SCORE FORMULA AUDIT ===")
    # 1-WL color refinement from scratch
    colors = [0] * 16
    history = [list(colors)]
    while True:
        sigs = [(colors[v], tuple(sorted(colors[u] for u in H_adj[v]))) for v in range(16)]
        uniq = sorted(set(sigs))
        new_colors = [uniq.index(s) for s in sigs]
        if len(set(new_colors)) == len(set(colors)):
            break
        colors = new_colors
        history.append(list(colors))

    classes = sorted([tuple(v for v in range(16) if colors[v] == c) for c in set(colors)])
    expected_classes = [(0,3),(1,4),(2,7),(5,8),(6,9),(10,15),(11,14),(12,13)]
    assert classes == expected_classes, f"Classes mismatch: {classes}"
    print(f"  1-WL stabilized in {len(history)-1} refinement steps to exact classes: {classes}")
    assert all((a in L_set) != (b in L_set) for a, b in classes)

    # Enumerate ALL graph homomorphisms f: H -> H by backtracking
    order = list(range(16))
    # Order vertices for fast BFS pruning
    bfs_order = [0]
    vis = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for w in sorted(H_adj[u]):
            if w not in vis:
                vis.add(w)
                bfs_order.append(w)
                q.append(w)
    pos = {v: i for i, v in enumerate(bfs_order)}
    prev_nbrs = [[u for u in H_adj[v] if pos[u] < pos[v]] for v in bfs_order]

    homs = []
    f_arr = [-1] * 16
    def backtrack(idx):
        if idx == 16:
            homs.append(tuple(f_arr))
            return
        v = bfs_order[idx]
        pns = prev_nbrs[idx]
        if not pns:
            cands = range(16)
        else:
            cands = set(H_adj[f_arr[pns[0]]])
            for u in pns[1:]:
                cands &= H_adj[f_arr[u]]
        for cand in cands:
            f_arr[v] = cand
            backtrack(idx + 1)
        f_arr[v] = -1

    backtrack(0)
    print(f"  Total graph homomorphisms f: H -> H = {len(homs)}")

    # Check automorphisms of H
    auts = [f for f in homs if len(set(f)) == 16]
    print(f"  Total automorphisms of H = {len(auts)}")
    tau_map = {}
    for a, b in classes:
        tau_map[a] = b
        tau_map[b] = a
    tau = tuple(tau_map[i] for i in range(16))
    ident = tuple(range(16))
    assert ident in auts and tau in auts and len(auts) == 2, f"Auts: {auts}"

    # Verify tau induces face permutation (0 5)(1 6)(3 4) and fixes edge (5,8)
    face_perm = [5, 6, 2, 4, 3, 0, 1]
    for (u, v), (a, b) in H_edges.items():
        e2 = tuple(sorted((tau[u], tau[v])))
        fp2 = tuple(sorted((face_perm[a], face_perm[b])))
        assert H_edges[e2] == fp2
    assert tuple(sorted((tau[5], tau[8]))) == (5, 8)
    print("  Verified Aut(H) = {id, tau}, tau induces (0 5)(1 6)(3 4) on faces and fixes edge (5,8).")

    # NOW TEST THE LITERAL SCORE FORMULA IN LINE 141 vs FIXED FORMULA!
    def build_scores(factor_D):
        # factor_D = 1.0 -> literal line 141: D += eps*(b_z.n_{z'} + b_{z'}.n_z), s += eps*(-||n_z||^2)
        # factor_D = 2.0 -> fixed:            D += eps*2*(b_z.n_{z'} + b_{z'}.n_z), s += eps*(-||n_z||^2)
        s = [0.0] * 16
        D = [[0.0]*16 for _ in range(16)]
        # Use step sizes eps = 1, 1e-3, 1e-6, ...
        eps = 1.0
        for step_idx in range(len(history) - 1):
            old_c = history[step_idx]
            num_c = max(old_c) + 1
            b = [[1 if old_c[z] == k else 0 for k in range(num_c)] for z in range(16)]
            n = [[sum(1 for u in H_adj[z] if old_c[u] == k) for k in range(num_c)] for z in range(16)]
            for z in range(16):
                s[z] += eps * (-sum(x*x for x in n[z]))
            for z in range(16):
                for zp in range(16):
                    dot1 = sum(b[z][k] * n[zp][k] for k in range(num_c))
                    dot2 = sum(b[zp][k] * n[z][k] for k in range(num_c))
                    D[z][zp] += eps * factor_D * (dot1 + dot2)
            eps *= 1e-4
        return s, D

    def eval_Q(f, s, D):
        return sum(s[f[v]] for v in range(16)) + sum(D[f[u]][f[v]] for u, v in H_edges)

    # Test LITERAL line 141 (factor_D = 1.0)
    s_lit, D_lit = build_scores(1.0)
    q_id_lit = eval_Q(ident, s_lit, D_lit)
    q_hom_lit = [(eval_Q(f, s_lit, D_lit), f) for f in homs]
    max_q_hom_lit, best_hom_lit = max(q_hom_lit)
    # Also check constant vertex map to deg-2 vertex 10
    q_const10_lit = eval_Q((10,)*16, s_lit, D_lit)
    print(f"\n  [BUG TEST] Literal line 141 formula (D += b_z.n_z' + b_z'.n_z, s += -||n_z||^2):")
    print(f"    Q(id)          = {q_id_lit:.6f}")
    print(f"    Q(const 10)    = {q_const10_lit:.6f}  (all-vertex-map counterexample!)")
    print(f"    max Q(hom)     = {max_q_hom_lit:.6f}  achieved by {best_hom_lit}")
    num_beating_id = sum(1 for qv, _ in q_hom_lit if qv > q_id_lit + 1e-12)
    print(f"    Number of homomorphisms strictly beating Q(id): {num_beating_id} / {len(homs)}!")

    # Test FIXED formula (factor_D = 2.0)
    s_fix, D_fix = build_scores(2.0)
    q_hom_fix = [(eval_Q(f, s_fix, D_fix), f) for f in homs]
    max_q_hom_fix = max(qv for qv, _ in q_hom_fix)
    maximizers_fix = [f for qv, f in q_hom_fix if abs(qv - max_q_hom_fix) < 1e-12]
    second_max_fix = max(qv for qv, f in q_hom_fix if f not in (ident, tau))
    print(f"\n  [FIX TEST] Corrected formula (D += 2*(b_z.n_z' + b_z'.n_z), s += -||n_z||^2):")
    print(f"    max Q(hom)     = {max_q_hom_fix:.6f}")
    print(f"    Maximizing homomorphisms: count={len(maximizers_fix)}, exact match {{id, tau}}={set(maximizers_fix) == {ident, tau}}")
    print(f"    Strict gap to next best homomorphism: {max_q_hom_fix - second_max_fix:.6e}")
    assert set(maximizers_fix) == {ident, tau} and max_q_hom_fix > second_max_fix + 1e-12

    # Also verify exact global maximum over ALL 16^16 vertex maps (step-by-step induction check)
    # At step 0: old_c = all 0, Q_0(f) = sum_v (2 deg(v) deg(f(v)) - deg(f(v))^2)
    # = sum_v (deg(v)^2 - (deg(v) - deg(f(v)))^2), maximized uniquely when deg(f(v)) = deg(v)!
    # Check at each refinement step that Delta Q on old-color-preserving maps equals sum_v (||n_v||^2 - ||n_v - n_{f(v)}||^2)
    for step_idx in range(len(history) - 1):
        old_c = history[step_idx]
        num_c = max(old_c) + 1
        b = [[1 if old_c[z] == k else 0 for k in range(num_c)] for z in range(16)]
        n = [[sum(1 for u in H_adj[z] if old_c[u] == k) for k in range(num_c)] for z in range(16)]
        ds = [-sum(x*x for x in n[z]) for z in range(16)]
        dD = [[2 * (sum(b[z][k]*n[zp][k] for k in range(num_c)) + sum(b[zp][k]*n[z][k] for k in range(num_c)))
               for zp in range(16)] for z in range(16)]
        # Sample 200 random old-color-preserving maps f: V(H) -> V(H)
        by_old = {}
        for z in range(16):
            by_old.setdefault(old_c[z], []).append(z)
        rng = random.Random(42 + step_idx)
        for _ in range(200):
            f = [rng.choice(by_old[old_c[v]]) for v in range(16)]
            lhs = eval_Q(f, ds, dD)
            rhs = sum(sum(x*x for x in n[v]) - sum((n[v][k]-n[f[v]][k])**2 for k in range(num_c)) for v in range(16))
            assert lhs == rhs
    print("  Verified exact algebraic identity Delta Q(f) = sum_v (||n_v||^2 - ||n_v - n_{f(v)}||^2) with factor 2 on D.")

# ============================================================================
# 6. SECTION 7: EXPLICIT 3-EDGE-COLORING OF H & COMPLETION SANITY CHECK
# ============================================================================
def verify_section7(H_edges, H_adj, L_set, R_set):
    print("\n=== [7] SECTION 7: 3-EDGE-COLORING & GROUP COMPLETION CHECK ===")
    edges_list = list(H_edges.keys())
    # Backtrack to find an explicit proper 3-edge-coloring of H
    used = [set() for _ in range(16)]
    col = {}
    def color_bt(idx):
        if idx == len(edges_list):
            return True
        u, v = edges_list[idx]
        for c in (1, 2, 3):
            if c not in used[u] and c not in used[v]:
                used[u].add(c)
                used[v].add(c)
                col[(u, v)] = c
                if color_bt(idx + 1):
                    return True
                used[u].remove(c)
                used[v].remove(c)
                del col[(u, v)]
        return False
    assert color_bt(0)
    missing_L = {c: [v for v in sorted(L_set) if c not in used[v]] for c in (1, 2, 3)}
    missing_R = {c: [v for v in sorted(R_set) if c not in used[v]] for c in (1, 2, 3)}
    print(f"  Explicit 3-edge-coloring found!")
    for c in (1, 2, 3):
        assert len(missing_L[c]) == len(missing_R[c])
        print(f"    Color {c}: missing on Left = {missing_L[c]}, missing on Right = {missing_R[c]}")

    # Build a concrete 4-group completion with n=2, m=1 and verify simple, bipartite, 3-regular
    n, m = 2, 1
    rng = random.Random(123)
    # Vertices: ('L' or 'R', group g in 0..3, 'seed', copy k, v in L/R) or ('L'/'R', g, 'iso', j)
    edges_R = []
    for g in range(4):
        for k in range(n):
            for (u, v) in edges_list:
                lu, rv = (u, v) if u in L_set else (v, u)
                edges_R.append((('L', g, 'seed', k, lu), ('R', g, 'seed', k, rv)))
    for g in range(4):
        for c in (1, 2, 3):
            left_list = [('L', g, 'seed', k, v) for k in range(n) for v in missing_L[c]] + [('L', g, 'iso', j) for j in range(m*n)]
            g2 = (g + c) % 4
            right_list = [('R', g2, 'seed', k, v) for k in range(n) for v in missing_R[c]] + [('R', g2, 'iso', j) for j in range(m*n)]
            assert len(left_list) == len(right_list)
            rng.shuffle(right_list)
            for a, b in zip(left_list, right_list):
                edges_R.append((a, b))
    # Check simple (no duplicate edges), bipartite, 3-regular
    assert len(edges_R) == len(set(edges_R)), "Parallel edge found in completion!"
    deg_R = Counter()
    for a, b in edges_R:
        assert a[0] == 'L' and b[0] == 'R'
        deg_R[a] += 1
        deg_R[b] += 1
    assert all(d == 3 for d in deg_R.values())
    assert len(deg_R) == 4 * 2 * (8 + m) * n
    print(f"  Concrete 4-group completion (n={n}, m={m}): {len(deg_R)} vertices, {len(edges_R)} edges, simple, bipartite, 3-regular!")

    # Numerical check of §6 contraction inequality & §7 multinomial mode inequality
    rng = random.Random(999)
    for _ in range(500):
        # Random nonconstant f >= 0 with E[f^3] = 1 on 10 uniform atoms
        raw = [rng.random() ** 2 for _ in range(10)]
        norm3 = (sum(x**3 for x in raw) / 10) ** (1/3)
        f = [x / norm3 for x in raw]
        a = sum(x*x for x in f) / 10
        lhs_id = sum(((x - 1)**2) * (2*x + 1) for x in f) / 10
        assert abs(lhs_id - 3*(1 - a)) < 1e-12
        norm_f2_1 = (sum(abs(x*x - 1)**1.5 for x in f) / 10) ** (2/3)
        assert norm_f2_1 <= math.sqrt(6*(1 - a)) + 1e-12
    print("  Verified §6 algebraic identity and Hölder bound on 500 random distributions.")

if __name__ == '__main__':
    T_adj, T_prime, H_edges, H_adj, L_set, R_set = verify_geometry()
    verify_sym3_f5()
    verify_section3_independent(T_adj, T_prime)
    verify_section4(H_edges, T_prime)
    verify_section5(H_edges, H_adj, L_set, R_set)
    verify_section7(H_edges, H_adj, L_set, R_set)
    print("\nALL INDEPENDENT CHECKS FINISHED.")
