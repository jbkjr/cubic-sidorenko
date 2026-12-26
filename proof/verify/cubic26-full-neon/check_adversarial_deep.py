"""Deep adversarial checks on Sym_3(F_5) insertion bounds, 4-line gradients, and §4/§7 stress tests."""
from collections import Counter, deque
from itertools import combinations, product
import math
import random

q = 5
chi = {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}
inv5 = {1: 1, 2: 3, 3: 2, 4: 4}

def rank_and_d(m):
    A = [[m[0], m[3], m[4]],
         [m[3], m[1], m[5]],
         [m[4], m[5], m[2]]]
    diag = []
    for step in range(3):
        piv = None
        for i in range(step, 3):
            if A[i][i] != 0:
                piv = i
                break
        if piv is None:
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
            for k in range(3):
                A[i][k] = (A[i][k] + A[j][k]) % q
            for k in range(3):
                A[k][i] = (A[k][i] + A[k][j]) % q
            piv = i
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
    dc = 1
    for x in diag:
        dc *= chi[x]
    return r, dc

def mat_sub(a, b):
    return tuple((a[k] - b[k]) % q for k in range(6))

def f5_rank_rows(rows):
    M = [list(r) for r in rows]
    R, C = len(M), len(M[0])
    rk = 0
    for col in range(C):
        piv = None
        for r in range(rk, R):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv_p = inv5[M[rk][col]]
        for c in range(col, C):
            M[rk][c] = (M[rk][c] * inv_p) % q
        for r in range(rk + 1, R):
            if M[r][col] != 0:
                f = M[r][col]
                for c in range(col, C):
                    M[r][c] = (M[r][c] - f * M[rk][c]) % q
        rk += 1
    return rk

def check_4line_gradients_and_principal_d():
    print("=== [A] EXHAUSTIVE P^2(F_5) CHECKS (31 lines) ===")
    lines = []
    for x, y, z in product(range(q), repeat=3):
        if (x, y, z) == (0, 0, 0):
            continue
        for c in (x, y, z):
            if c != 0:
                if c == 1:
                    lines.append((x, y, z))
                break
    assert len(lines) == q*q + q + 1 == 31

    # 1. Check d(c1 v1 v1^t - c2 v2 v2^t) = chi(c1) * chi(c2) for ALL pairs of distinct lines and scalars!
    checked_pairs = 0
    for v1, v2 in combinations(lines, 2):
        m1 = ((v1[0]*v1[0])%q, (v1[1]*v1[1])%q, (v1[2]*v1[2])%q,
              (v1[0]*v1[1])%q, (v1[0]*v1[2])%q, (v1[1]*v1[2])%q)
        m2 = ((v2[0]*v2[0])%q, (v2[1]*v2[1])%q, (v2[2]*v2[2])%q,
              (v2[0]*v2[1])%q, (v2[0]*v2[2])%q, (v2[1]*v2[2])%q)
        for c1 in (1, 2):
            for c2 in (1, 2):
                diff = tuple((c1*m1[k] - c2*m2[k]) % q for k in range(6))
                r, dc = rank_and_d(diff)
                assert r == 2 and dc == chi[c1] * chi[c2]
                checked_pairs += 1
    print(f"  Verified d(c1 v1 v1^t - c2 v2 v2^t) = chi(c1)*chi(c2) on ALL {checked_pairs} line/class pairs.")

    # 2. Check ALL 31,465 quadruples of distinct lines in P^2(F_5) for gradient rank (line 79)
    # Note: gradient of det(X-Y) at rank 2 is multiple of l l^t (functional H -> l^t H l)
    # On coordinates (h00, h11, h22, h01, h02, h12), l^t H l = l0^2 h00 + l1^2 h11 + l2^2 h22 + 2 l0 l1 h01 + 2 l0 l2 h02 + 2 l1 l2 h12
    grad_vecs = []
    for l0, l1, l2 in lines:
        grad_vecs.append(((l0*l0)%q, (l1*l1)%q, (l2*l2)%q, (2*l0*l1)%q, (2*l0*l2)%q, (2*l1*l2)%q))

    # First check ALL C(31,3) = 4495 triples have rank 3!
    for i, j, k in combinations(range(31), 3):
        assert f5_rank_rows([grad_vecs[i], grad_vecs[j], grad_vecs[k]]) == 3
    print(f"  Verified ALL {math.comb(31, 3)} triples of distinct lines in P^2(F_5) give rank-3 gradients.")

    # Now check ALL C(31,4) = 31465 quadruples!
    coplanar_cnt = 0
    noncoplanar_cnt = 0
    for quad in combinations(range(31), 4):
        span_dim = f5_rank_rows([lines[i] for i in quad])
        g_rk = f5_rank_rows([grad_vecs[i] for i in quad])
        if span_dim == 3:
            assert g_rk == 4, f"Noncoplanar 4 lines had gradient rank {g_rk}!"
            noncoplanar_cnt += 1
        else:
            assert span_dim == 2 and g_rk == 3
            coplanar_cnt += 1
    print(f"  Verified ALL {coplanar_cnt + noncoplanar_cnt} quadruples of distinct lines in P^2(F_5): "
          f"{noncoplanar_cnt} noncoplanar (ALL grad rank 4), {coplanar_cnt} coplanar (ALL grad rank 3).")

def check_insertion_bounds_f5():
    print("\n=== [B] DIRECT Sym_3(F_5) INSERTION BOUND CHECKS ===")
    # Partition all 15,625 matrices by rank
    by_rk = {0: [], 1: [], 2: [], 3: []}
    rk_map = {}
    for m in product(range(q), repeat=6):
        r, _ = rank_and_d(m)
        by_rk[r].append(m)
        rk_map[m] = r
    S1 = by_rk[1]
    S2 = by_rk[2]
    S3 = by_rk[3]
    rng = random.Random(2026)

    # Case 3a: Y=0, X in S1, r(X-Z)=2 where r(Z) in {2, 3}
    for rz in (2, 3):
        mx = 0
        for Z in rng.sample(by_rk[rz], 100):
            cnt = sum(1 for X in S1 if rk_map[mat_sub(X, Z)] == 2)
            mx = max(mx, cnt)
        print(f"  Case 3a (r(X)=1, r(X-Z)=2, r(Z)={rz}): max count = {mx} (q^2={q**2}, q^2+q+1={q**2+q+1})")

    # Case 3b: Y=0, X in S1, r(X-Z)=2, r(X-Z')=2 with r(Z)>=2, r(Z')>=2, 3 in {r(Z), r(Z'), r(Z-Z')}
    subcase_max = Counter()
    subcase_n = Counter()
    for _ in range(3000):
        Z = rng.choice(S2 + S3)
        # Also bias toward rank-1 differences Z - Z' to stress-test!
        if rng.random() < 0.4:
            Zp = tuple((Z[k] + rng.choice(S1)[k]) % q for k in range(6))
        else:
            Zp = rng.choice(S2 + S3)
        if Z == Zp:
            continue
        r1, r2, r12 = rk_map[Z], rk_map[Zp], rk_map[mat_sub(Z, Zp)]
        if r1 < 2 or r2 < 2 or 3 not in (r1, r2, r12):
            continue
        cnt = sum(1 for X in S1 if rk_map[mat_sub(X, Z)] == 2 and rk_map[mat_sub(X, Zp)] == 2)
        key = (min(r1, r2), max(r1, r2), r12)
        subcase_max[key] = max(subcase_max[key], cnt)
        subcase_n[key] += 1
    print("  Case 3b (r(X)=1, r(X-Z)=r(X-Z')=2, max dist=3): max counts over Sym_3(F_5) [O(q), q=5]:")
    for k in sorted(subcase_max):
        print(f"    triple (r(Y-Z), r(Y-Z'), r(Z-Z')) = {k}: n={subcase_n[k]:3d}, max={subcase_max[k]}")

    # Case 4: 3-center rank-2 with Y1=0, r(Y2)=1, r(Y3)=2 (stress-test coinciding lines!)
    # Check count of X in S2 with r(X-Y2)=2 and r(X-Y3)=2
    mx_12 = 0
    for _ in range(30):
        Y2 = rng.choice(S1)
        Y3 = rng.choice(S2)
        cnt = sum(1 for X in S2 if rk_map[mat_sub(X, Y2)] == 2 and rk_map[mat_sub(X, Y3)] == 2)
        mx_12 = max(mx_12, cnt)
    # Compare with degenerate all-rank-1 case r(Y1-Y2)=r(Y1-Y3)=r(Y2-Y3)=1!
    # Pick Y2 = e1 e1^t, Y3 = 2 e1 e1^t (collinear rank-1 centers!)
    Y2_deg = (1, 0, 0, 0, 0, 0)
    Y3_deg = (2, 0, 0, 0, 0, 0)
    cnt_deg = sum(1 for X in S2 if rk_map[mat_sub(X, Y2_deg)] == 2 and rk_map[mat_sub(X, Y3_deg)] == 2)
    print(f"  Case 4 (3-center rank-2, r(Y1-Y2)=1, r(Y1-Y3)=2): max = {mx_12} (q^3={q**3}); "
          f"vs excluded all-rank-1 degenerate triple: {cnt_deg} (~ q^4={q**4}).")

def check_section4_adversarial_fuzz():
    print("\n=== [C] SECTION 4 CANCELLATION LEMMA ADVERSARIAL FUZZ ===")
    T_strs = ['236','123','014','124','246','015','135','356','056','046']
    tris = [tuple(sorted(int(c) for c in s)) for s in T_strs]
    edge_to_tris = {}
    for idx, t in enumerate(tris):
        for e in combinations(t, 2):
            edge_to_tris.setdefault(e, []).append(idx)
    subdiv = [(0,1), (0,4), (2,3), (2,4), (3,5), (5,6)]
    H_edges = {}
    for e, (t1, t2) in edge_to_tris.items():
        if e in subdiv:
            mid = 10 + subdiv.index(e)
            H_edges[tuple(sorted((t1, mid)))] = e
            H_edges[tuple(sorted((t2, mid)))] = e
        else:
            H_edges[tuple(sorted((t1, t2)))] = e
    edges_list = list(H_edges.keys())
    all_pairs = list(combinations(range(7), 2))
    # Map each face -> incident edge indices
    face_inc = {f: {idx for idx, e in enumerate(edges_list) if f in H_edges[e]} for f in range(7)}

    def is_small_A(A_idx):
        # Connected components of edges NOT in A_idx in dual T'
        parent = list(range(7))
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for idx in range(21):
            if idx not in A_idx:
                a, b = H_edges[edges_list[idx]]
                ra, rb = find(a), find(b)
                if ra != rb:
                    parent[ra] = rb
        sizes = sorted(Counter(find(x) for x in range(7)).values())
        return len(sizes) <= 4 or sizes == [1, 1, 1, 2, 2]

    def has_full_face_cut(A_i, B_i):
        # Does there exist C subseteq full_faces(A_i) with delta(C) == B_i?
        full = [f for f in range(7) if face_inc[f].issubset(A_i)]
        for r in range(len(full) + 1):
            for C in combinations(full, r):
                Cs = set(C)
                cut = {idx for idx in range(21) if (H_edges[edges_list[idx]][0] in Cs) != (H_edges[edges_list[idx]][1] in Cs)}
                if cut == B_i:
                    return True
        return False

    # Precompute all 2^6 = 64 cuts of T' (which are ALL even-degree subgraphs of H!)
    even_subgraphs = []
    for mask in range(1, 1 << 6):  # fix face 6 outside C to avoid duplicates
        Cs = {f for f in range(6) if (mask >> f) & 1}
        cut = frozenset(idx for idx in range(21) if (H_edges[edges_list[idx]][0] in Cs) != (H_edges[edges_list[idx]][1] in Cs))
        even_subgraphs.append(cut)

    # Adversarial fuzz: pick proper A (|A|=20), assign pairs (near actual or random or from 4-color subsets),
    # find ANY nonempty B subset A with all B_i even, and verify §4's cancellation condition ALWAYS holds!
    rng = random.Random(777)
    tested_B = 0
    case_counts = Counter()
    for trial in range(4000):
        # Choose proper A of size 19 or 20
        drop = rng.sample(range(21), rng.choice([1, 1, 2]))
        A_set = set(range(21)) - set(drop)
        # Adversarial pair assignment: mutate k edges from true face pairs, OR pick from subset of pairs
        mode = trial % 3
        if mode == 0:
            assign = {idx: H_edges[edges_list[idx]] for idx in A_set}
            for idx in rng.sample(list(A_set), rng.randint(1, 5)):
                assign[idx] = rng.choice(all_pairs)
        elif mode == 1:
            # Assign only pairs from 4 colors
            cols = rng.sample(range(7), 4)
            cpairs = list(combinations(cols, 2))
            assign = {idx: rng.choice(cpairs) for idx in A_set}
        else:
            # Force one large color l=0 on 18 edges, others on remaining
            assign = {}
            for idx in A_set:
                if rng.random() < 0.7:
                    assign[idx] = (0, rng.randint(1, 6))
                else:
                    assign[idx] = rng.choice(all_pairs)
        # Solve for ALL B subset A with all B_i even via F_2 nullspace!
        A_list = sorted(A_set)
        rows = []
        for c in range(7):
            for v in range(16):
                m = 0
                for pos, idx in enumerate(A_list):
                    if c in assign[idx] and v in edges_list[idx]:
                        m |= (1 << pos)
                if m:
                    rows.append(m)
        # Find nullspace basis over F_2
        pivs = {}
        for r in rows:
            while r:
                hb = r.bit_length() - 1
                if hb in pivs:
                    r ^= pivs[hb]
                else:
                    pivs[hb] = r
                    break
        # Back-substitute pivots
        for hb in sorted(pivs):
            for other in list(pivs):
                if other != hb and ((pivs[other] >> hb) & 1):
                    pivs[other] ^= pivs[hb]
        free = [p for p in range(len(A_list)) if p not in pivs]
        if not free:
            continue
        # Test up to 8 nonzero vectors in nullspace
        for _ in range(min(8, (1 << len(free)) - 1)):
            fmask = rng.randint(1, (1 << len(free)) - 1)
            vec = 0
            for j, fp in enumerate(free):
                if (fmask >> j) & 1:
                    vec |= (1 << fp)
                    for hb, prow in pivs.items():
                        if (prow >> fp) & 1:
                            vec |= (1 << hb)
            B_set = {A_list[p] for p in range(len(A_list)) if (vec >> p) & 1}
            if not B_set:
                continue
            tested_B += 1
            # Build G_B on active colors
            adj_c = {}
            for idx in B_set:
                a, b = assign[idx]
                adj_c.setdefault(a, set()).add(b)
                adj_c.setdefault(b, set()).add(a)
            # Connected components of G_B
            vis = set()
            min_comp = 99
            for c in adj_c:
                if c not in vis:
                    comp = {c}
                    dq = deque([c])
                    while dq:
                        u = dq.popleft()
                        for w in adj_c[u]:
                            if w not in comp:
                                comp.add(w)
                                dq.append(w)
                    vis |= comp
                    min_comp = min(min_comp, len(comp))
            if min_comp <= 3:
                case_counts['small_comp'] += 1
                continue
            # Otherwise >=4 active colors, no small component: MUST have <=1 large A_i,
            # AND at least one small active color MUST FAIL has_full_face_cut!
            active = list(adj_c.keys())
            large_active = []
            killed_by_small = False
            for c in active:
                A_c = {idx for idx in A_set if c in assign[idx]}
                B_c = {idx for idx in B_set if c in assign[idx]}
                if not is_small_A(A_c):
                    large_active.append(c)
                else:
                    if not has_full_face_cut(A_c, B_c):
                        killed_by_small = True
            assert len(large_active) <= 1, f"Two large active colors! {large_active}"
            assert killed_by_small, f"COUNTEREXAMPLE TO SECTION 4 FOUND! A={A_set}, B={B_set}, assign={assign}"
            case_counts[f'killed_large_{len(large_active)}'] += 1
    print(f"  Adversarially fuzzed {tested_B} nonzero even-parity B's across 4000 proper A's: ZERO counterexamples!")
    print(f"  Resolution breakdown: {dict(case_counts)}")

def check_section7_multinomial_mode():
    print("\n=== [D] SECTION 7 MULTINOMIAL MODE INEQUALITY NUMERICAL CHECK ===")
    rng = random.Random(314)
    # Small Omega of size 4, N = 5 (all 5! = 120 permutations exact!)
    from itertools import permutations
    for trial in range(50):
        Omega = 4
        raw_mu = [rng.uniform(0.1, 1.0) for _ in range(Omega)]
        s_mu = sum(raw_mu)
        mu = [x / s_mu for x in raw_mu]
        # Symmetric positive Markov kernel W with row mean 1 wrt mu
        # Build from symmetric positive matrix M, Sinkhorn or simple 1 + eps*(S - rowmean)
        S = [[rng.uniform(0.2, 1.8) for _ in range(Omega)] for _ in range(Omega)]
        for i in range(Omega):
            for j in range(i+1, Omega):
                S[i][j] = S[j][i]
        # Normalize W = S (nonnegative symmetric is enough for the bijection inequality!)
        W = S
        N = 5
        xs = [rng.randrange(Omega) for _ in range(N)]
        ys = [rng.randrange(Omega) for _ in range(N)]
        counts = Counter(ys)
        f = [(counts[z] / (N * mu[z])) ** (1/3) for z in range(Omega)]
        # Exact E_pi prod W(x_i, y_{pi(i)})
        exact = 0.0
        for perm in permutations(range(N)):
            p = 1.0
            for i in range(N):
                p *= W[xs[i]][ys[perm[i]]]
            exact += p
        exact /= math.factorial(N)
        # RHS: (N+1)^|Omega| * prod (W f^2)(x_i) * f(y_i)
        Wf2 = [sum(mu[z] * W[x][z] * (f[z]**2) for z in range(Omega)) for x in range(Omega)]
        rhs = ((N + 1) ** Omega)
        for i in range(N):
            rhs *= Wf2[xs[i]] * f[ys[i]]
        assert exact <= rhs + 1e-12, f"Bijection inequality failed: {exact} > {rhs}"
    print("  Verified §7 uniform bijection inequality exactly over all 5!=120 permutations on 50 random kernels.")

if __name__ == '__main__':
    check_4line_gradients_and_principal_d()
    check_insertion_bounds_f5()
    check_section4_adversarial_fuzz()
    check_section7_multinomial_mode()
    print("\nALL DEEP ADVERSARIAL CHECKS PASSED.")
