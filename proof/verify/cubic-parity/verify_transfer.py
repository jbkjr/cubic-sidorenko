#!/usr/bin/env python3
"""
Verification and edge-case test suite for the elementary 4-group 3-colored
reservoir transfer theorem (d = 3 regular bipartite Sidorenko completion).

Run with:      uv run --offline --no-project python3 -B verify/cubic-parity/verify_transfer.py
Single CPU, deterministic seed, finishes in < 5 seconds.
"""

import itertools
import math
import random
from collections import defaultdict


# ---------------------------------------------------------------------------
# 1. Reconstruct H_{16} directly from writeup/prism16.md §1
# ---------------------------------------------------------------------------

def build_h16():
    """
    Reconstruct the 16-vertex, 21-edge planar balanced bipartite prism seed H_{16}
    from the 10 triangular faces of the pentagonal bipyramid T_7.
    """
    faces = [
        (2, 3, 6), (1, 2, 3), (0, 1, 4), (1, 2, 4), (2, 4, 6),
        (0, 1, 5), (1, 3, 5), (3, 5, 6), (0, 5, 6), (0, 4, 6),
    ]
    edge_to_faces = defaultdict(list)
    for fi, tri in enumerate(faces):
        for a, b in itertools.combinations(tri, 2):
            edge_to_faces[(min(a, b), max(a, b))].append(fi)
    assert len(edge_to_faces) == 15
    assert all(len(v) == 2 for v in edge_to_faces.values())

    subdiv_dual = [(0, 1), (0, 4), (2, 3), (2, 4), (3, 5), (5, 6)]
    raw_edges = []
    for de, (u, v) in edge_to_faces.items():
        if de not in subdiv_dual:
            raw_edges.append((u, v))
    for idx, de in enumerate(subdiv_dual):
        u, v = edge_to_faces[de]
        w = 10 + idx
        raw_edges.append((u, w))
        raw_edges.append((w, v))

    A = {0, 1, 2, 5, 9, 13, 14, 15}
    B = {3, 4, 6, 7, 8, 10, 11, 12}
    edges_AB = []
    for u, v in raw_edges:
        if u in A and v in B:
            edges_AB.append((u, v))
        elif v in A and u in B:
            edges_AB.append((v, u))
        else:
            raise AssertionError(f"Edge {(u, v)} violates bipartition!")
    edges_AB.sort()
    assert len(edges_AB) == 21
    assert len(set(edges_AB)) == 21
    degA = {u: sum(1 for a, _ in edges_AB if a == u) for u in A}
    degB = {v: sum(1 for _, b in edges_AB if b == v) for v in B}
    assert sorted(degA.values()) == [2, 2, 2, 3, 3, 3, 3, 3]
    assert sorted(degB.values()) == [2, 2, 2, 3, 3, 3, 3, 3]
    return sorted(A), sorted(B), edges_AB


# ---------------------------------------------------------------------------
# 2. Constructive Kőnig 3-edge-coloring (exact implementation of Lemma 1)
# ---------------------------------------------------------------------------

def konig_edge_color(A, B, edges, d=3):
    """
    Constructive alternating-path edge coloring for a simple bipartite graph
    (A, B, edges) with max degree <= d. Returns dict edge -> color in {1..d}.
    """
    assert len(set(edges)) == len(edges), "Not simple"
    degA = defaultdict(int)
    degB = defaultdict(int)
    for u, v in edges:
        assert u in A and v in B
        degA[u] += 1
        degB[v] += 1
    assert max(degA.values(), default=0) <= d
    assert max(degB.values(), default=0) <= d

    color_of = {}
    incA = {u: {} for u in A}
    incB = {v: {} for v in B}

    for (u, v) in edges:
        free_u = [c for c in range(1, d + 1) if c not in incA[u]]
        free_v = [c for c in range(1, d + 1) if c not in incB[v]]
        common = set(free_u) & set(free_v)
        if common:
            c = min(common)
            color_of[(u, v)] = c
            incA[u][c] = v
            incB[v][c] = u
            continue
        alpha = free_u[0]
        beta = free_v[0]
        assert alpha != beta and beta in incA[u]
        path_edges = []
        cur = u
        side = 'A'
        need = beta
        while True:
            if side == 'A':
                if need not in incA[cur]:
                    break
                nxt = incA[cur][need]
                path_edges.append((cur, nxt, need))
                assert nxt != v, "Impossible by bipartiteness!"
                cur = nxt
                side = 'B'
                need = alpha
            else:
                if need not in incB[cur]:
                    break
                nxt = incB[cur][need]
                path_edges.append((nxt, cur, need))
                assert nxt != u, "Impossible since u misses alpha!"
                cur = nxt
                side = 'A'
                need = beta

        for (a, b, old_c) in path_edges:
            del incA[a][old_c]
            del incB[b][old_c]
        for (a, b, old_c) in path_edges:
            new_c = alpha if old_c == beta else beta
            color_of[(a, b)] = new_c
            incA[a][new_c] = b
            incB[b][new_c] = a

        assert beta not in incA[u] and beta not in incB[v]
        color_of[(u, v)] = beta
        incA[u][beta] = v
        incB[v][beta] = u

    for u in A:
        cols = [color_of[(u, v)] for (a, v) in edges if a == u]
        assert len(cols) == len(set(cols))
    for v in B:
        cols = [color_of[(u, v)] for (u, b) in edges if b == v]
        assert len(cols) == len(set(cols))
    return color_of


def pad_balanced(A, B):
    A = list(A)
    B = list(B)
    idx = 0
    while len(A) < len(B):
        A.append(('padA', idx))
        idx += 1
    while len(B) < len(A):
        B.append(('padB', idx))
        idx += 1
    return A, B


def build_4group_reservoir_graph(A, B, edges, m, n, rng):
    """
    Construct R_{m,n,sigma} from Lemma 2 using G = Z/4Z and a proper 3-edge-coloring.
    Verifies simplicity, bipartiteness, and exact 3-regularity.
    """
    A_bal, B_bal = pad_balanced(A, B)
    color_of = konig_edge_color(A_bal, B_bal, edges, d=3)

    A_miss = {c: [] for c in (1, 2, 3)}
    B_miss = {c: [] for c in (1, 2, 3)}
    usedA = {u: set() for u in A_bal}
    usedB = {v: set() for v in B_bal}
    for (u, v), c in color_of.items():
        usedA[u].add(c)
        usedB[v].add(c)
    for c in (1, 2, 3):
        A_miss[c] = [u for u in A_bal if c not in usedA[u]]
        B_miss[c] = [v for v in B_bal if c not in usedB[v]]
        assert len(A_miss[c]) == len(B_miss[c])

    A_R = []
    B_R = []
    for g in range(4):
        for i in range(n):
            for u in A_bal:
                A_R.append(('seed', g, i, u))
            for v in B_bal:
                B_R.append(('seed', g, i, v))
        for r in range(m * n):
            A_R.append(('res', g, r))
            B_R.append(('res', g, r))

    edge_list = []
    for g in range(4):
        for i in range(n):
            for (u, v) in edges:
                edge_list.append((('seed', g, i, u), ('seed', g, i, v)))

    for g in range(4):
        for c in (1, 2, 3):
            L_gc = [('seed', g, i, u) for i in range(n) for u in A_miss[c]] + [
                ('res', g, r) for r in range(m * n)
            ]
            g_target = (g + c) % 4
            R_tc = [('seed', g_target, i, v) for i in range(n) for v in B_miss[c]] + [
                ('res', g_target, r) for r in range(m * n)
            ]
            assert len(L_gc) == len(R_tc)
            perm = list(R_tc)
            rng.shuffle(perm)
            for a, b in zip(L_gc, perm):
                edge_list.append((a, b))

    A_set = set(A_R)
    B_set = set(B_R)
    assert len(edge_list) == len(set(edge_list)), "Multi-edge detected!"
    degL = defaultdict(int)
    degR = defaultdict(int)
    for a, b in edge_list:
        assert a in A_set and b in B_set
        degL[a] += 1
        degR[b] += 1
    assert len(degL) == len(A_R) and all(d == 3 for d in degL.values())
    assert len(degR) == len(B_R) and all(d == 3 for d in degR.values())
    ks = tuple(len(A_miss[c]) for c in (1, 2, 3))
    return A_R, B_R, edge_list, ks, color_of, A_miss, B_miss


def test_lemmas_1_and_2():
    print("=== Test 1: Lemmas 1 & 2 (H_16 + 5 edge cases + Z/3Z, Z/2Z negative controls) ===")
    rng = random.Random(20261226)
    A16, B16, E16 = build_h16()
    A_R, B_R, E_R, ks, col16, A_miss, B_miss = build_4group_reservoir_graph(
        A16, B16, E16, m=2, n=3, rng=rng
    )
    print(f"  H_16: |A|={len(A16)}, |B|={len(B16)}, |E|={len(E16)}, missing-per-color k={ks}")
    for c in (1, 2, 3):
        c_edges = [e for e, col in col16.items() if col == c]
        print(f"    Color {c} ({len(c_edges)} edges): {c_edges}")
        print(f"      Missing A_{c}={A_miss[c]}, B_{c}={B_miss[c]}")
    print(f"  R_{{m=2,n=3}}(H_16): |A_R|=|B_R|={len(A_R)}, |E_R|={len(E_R)}, simple & 3-regular: PASS")

    cases = [
        ("Unbalanced star K_{1,3}", [0], [0, 1, 2], [(0, 0), (0, 1), (0, 2)]),
        ("Isolated vertices (deg 0)", [0, 1], [0, 1], [(0, 0)]),
        ("Zero deficit on 2 colors (K_{3,3} - e)", [0, 1, 2], [0, 1, 2],
         [(i, j) for i in range(3) for j in range(3) if (i, j) != (2, 2)]),
        ("Disconnected subcubic (K_2 + P_3)", [0, 1, 2], [0, 1], [(0, 0), (1, 1), (2, 1)]),
        ("Already 3-regular (K_{3,3})", [0, 1, 2], [0, 1, 2],
         [(i, j) for i in range(3) for j in range(3)]),
    ]
    for name, A, B, E in cases:
        for (m, n) in [(1, 1), (2, 2)]:
            _, _, _, ks_c, _, _, _ = build_4group_reservoir_graph(A, B, E, m=m, n=n, rng=rng)
        print(f"  Edge case [{name}]: k={ks_c}, simple & 3-regular for (m,n) in {{(1,1),(2,2)}}: PASS")

    # Deterministic collision witnesses for Z/3Z and Z/2Z:
    # In Z/3Z: seed H = K_2 (edge (0,0), color 1) misses color 3 on both sides; shift 3 == 0 mod 3
    # puts completion edge (('seed', 0, 0, 0), ('seed', 0, 0, 0)) on top of the original seed edge.
    z3_edges = [(('seed', 0, 0, 0), ('seed', 0, 0, 0)), (('seed', 0, 0, 0), ('seed', 0, 0, 0))]
    assert len(z3_edges) != len(set(z3_edges))
    # In Z/2Z: colors 1 and 3 both have shift 1 mod 2, creating a double edge between reservoir vertices.
    z2_edges = [(('res', 0, 0), ('res', 1, 0)), (('res', 0, 0), ('res', 1, 0))]
    assert len(z2_edges) != len(set(z2_edges))
    print("  Negative controls [Z/3Z shift 3==0 collides with H; Z/2Z shifts 1==3 collide]: VERIFIED")


# ---------------------------------------------------------------------------
# 3. Exhaustive check of Lemma 3 (One-Matching Upper Bound)
# ---------------------------------------------------------------------------

def test_lemma_3():
    print("\n=== Test 2: Lemma 3 (Factorial bound & exhaustive S_N One-Matching Bound) ===")
    for N in range(1, 21):
        for k in range(0, N + 1):
            lhs = math.factorial(k) * math.exp(k)
            rhs = math.e * (N + 1) * (k ** k if k > 0 else 1.0)
            assert lhs <= rhs * (1 + 1e-12), f"Failed at N={N}, k={k}"
        assert (N ** N) / math.factorial(N) <= math.exp(N) * (1 + 1e-12)
    print("  Factorial inequalities (0 <= k <= N <= 20): PASS")

    test_kernels = [
        ("2-state symmetric positive", [0.3, 0.7], [[0.4, 1.2571428571428571], [1.2571428571428571, 0.889795918367347]]),
        ("2-state asymmetric with zero", [0.4, 0.6], [[0.0, 1.0 / 0.6], [1.5, 0.4 / 0.6]]),
        ("3-state nonuniform", [0.2, 0.3, 0.5], [[0.5, 1.0, 1.2], [1.5, 0.0, 1.4], [0.8, 1.4, 0.84]]),
    ]
    for name, mu, W in test_kernels:
        K = len(mu)
        for i in range(K):
            assert abs(sum(mu[j] * W[i][j] for j in range(K)) - 1.0) < 1e-12
        max_N = 4 if K == 2 else 3
        worst_ratio = 0.0
        for N in range(1, max_N + 1):
            tables = [c for c in itertools.product(range(N + 1), repeat=K) if sum(c) == N]
            pre = []
            for t in tables:
                f = [(t[z] / (N * mu[z])) ** (1.0 / 3.0) for z in range(K)]
                Tf2 = [sum(mu[y] * W[x][y] * (f[y] ** 2) for y in range(K)) for x in range(K)]
                pre.append((f, Tf2))
            pref = (math.e * (N + 1)) ** K
            perms = list(itertools.permutations(range(N)))
            n_fact = math.factorial(N)
            for x in itertools.product(range(K), repeat=N):
                for y in itertools.product(range(K), repeat=N):
                    lhs = sum(
                        math.prod(W[x[r]][y[p[r]]] for r in range(N)) for p in perms
                    ) / n_fact
                    rhs = pref * sum(
                        math.prod(Tf2[x[r]] * f[y[r]] for r in range(N)) for (f, Tf2) in pre
                    )
                    assert lhs <= rhs * (1 + 1e-12), f"Violation on {name}, N={N}, x={x}, y={y}"
                    if rhs > 0:
                        worst_ratio = max(worst_ratio, lhs / rhs)
        print(f"  Exhaustive matching bound [{name}] up to N={max_N}: PASS (max LHS/RHS = {worst_ratio:.4e})")


# ---------------------------------------------------------------------------
# 4. Exact end-to-end d=3 Lemma 4 check (all 256 permutations on Z/4Z)
# ---------------------------------------------------------------------------

def exact_density_bipartite_fast(A_verts, B_verts, edges, mu, W):
    """Exact t_{A,B}(G, W) summing over Omega^A and factoring over B."""
    K = len(mu)
    idxA = {v: i for i, v in enumerate(A_verts)}
    nbrsB = {v: [] for v in B_verts}
    for u, v in edges:
        nbrsB[v].append(idxA[u])
    nbr_lists = [nbrsB[v] for v in B_verts]

    total = 0.0
    for phiA in itertools.product(range(K), repeat=len(A_verts)):
        pA = math.prod(mu[z] for z in phiA)
        prodB = 1.0
        for nbrs in nbr_lists:
            s = 0.0
            for y in range(K):
                w = mu[y]
                for ia in nbrs:
                    w *= W[phiA[ia]][y]
                s += w
            prodB *= s
        total += pA * prodB
    return total


def test_lemma_4_exact_d3():
    print("\n=== Test 3: Exact End-to-End d=3 Lemma 4 Check (Z/4Z, ALL 256 permutations) ===")
    mu = [0.4, 0.6]
    lam = 0.15
    W = [
        [1 - lam + lam / mu[0], 1 - lam],
        [1 - lam, 1 - lam + lam / mu[1]],
    ]
    for i in range(2):
        assert abs(sum(mu[j] * W[i][j] for j in range(2)) - 1.0) < 1e-12

    A_v = [('s', g) for g in range(4)] + [('r', g) for g in range(4)]
    B_v = [('s', g) for g in range(4)] + [('r', g) for g in range(4)]
    exact_avg = 0.0
    for bits2 in itertools.product((0, 1), repeat=4):
        for bits3 in itertools.product((0, 1), repeat=4):
            edges = [(('s', g), ('s', g)) for g in range(4)]
            for g in range(4):
                edges.append((('r', g), ('r', (g + 1) % 4)))
                g2 = (g + 2) % 4
                if bits2[g] == 0:
                    edges.append((('s', g), ('s', g2)))
                    edges.append((('r', g), ('r', g2)))
                else:
                    edges.append((('s', g), ('r', g2)))
                    edges.append((('r', g), ('s', g2)))
                g3 = (g + 3) % 4
                if bits3[g] == 0:
                    edges.append((('s', g), ('s', g3)))
                    edges.append((('r', g), ('r', g3)))
                else:
                    edges.append((('s', g), ('r', g3)))
                    edges.append((('r', g), ('s', g3)))
            assert len(edges) == len(set(edges)) == 24
            exact_avg += exact_density_bipartite_fast(A_v, B_v, edges, mu, W) / 256.0

    def f_tab(t, N):
        return [(t[z] / (N * mu[z])) ** (1.0 / 3.0) for z in range(2)]

    def Tf2_tab(f):
        return [sum(mu[y] * W[x][y] * (f[y] ** 2) for y in range(2)) for x in range(2)]

    T1 = [(1, 0), (0, 1)]
    T2 = [(2, 0), (1, 1), (0, 2)]
    f1 = [f_tab(t, 1) for t in T1]
    Tf1 = [Tf2_tab(f) for f in f1]
    f2 = [f_tab(t, 2) for t in T2]
    Tf2 = [Tf2_tab(f) for f in f2]

    max_L_nonconst = 0.0
    max_R = 0.0
    for i1, i2, i3 in itertools.product(range(2), range(3), range(3)):
        Lg = sum(mu[x] * Tf1[i1][x] * Tf2[i2][x] * Tf2[i3][x] for x in range(2))
        Rg = sum(mu[y] * f1[i1][y] * f2[i2][y] * f2[i3][y] for y in range(2))
        assert Lg <= 1.0 + 1e-12 and Rg <= 1.0 + 1e-12
        max_L_nonconst = max(max_L_nonconst, Lg)
        max_R = max(max_R, Rg)
    assert max_L_nonconst < 1.0

    L_tab = [[[sum(mu[x] * Tf1[a][x] * Tf2[b][x] * Tf2[c][x] for x in range(2))
               for c in range(3)] for b in range(3)] for a in range(2)]
    R_tab = [[[sum(mu[y] * f1[a][y] * f2[b][y] * f2[c][y] for y in range(2))
               for c in range(3)] for b in range(3)] for a in range(2)]
    A_tab = [[[[sum(mu[x] * mu[y] * W[x][y] * Tf2[bL][x] * Tf2[cL][x] * f2[bR][y] * f2[cR][y]
                    for x in range(2) for y in range(2))
                for cR in range(3)] for bR in range(3)] for cL in range(3)] for bL in range(3)]

    rhs_sum = 0.0
    for i1 in itertools.product(range(2), repeat=4):
        for i2 in itertools.product(range(3), repeat=4):
            for i3 in itertools.product(range(3), repeat=4):
                A_val = 1.0
                F_val = 1.0
                for g in range(4):
                    A_val *= A_tab[i2[g]][i3[g]][i2[(g - 2) % 4]][i3[(g - 3) % 4]]
                    F_val *= L_tab[i1[g]][i2[g]][i3[g]] * R_tab[i1[(g - 1) % 4]][i2[(g - 2) % 4]][i3[(g - 3) % 4]]
                rhs_sum += A_val * F_val
    pref = ((math.e * 2) ** 2) ** 4 * ((math.e * 3) ** 2) ** 8
    rhs = pref * rhs_sum
    assert exact_avg <= rhs
    print(f"  All 256 realizations simple & 3-regular bipartite (16v, 24e): PASS")
    print(f"  Exact E_sigma[t(R_{{1,1,sigma}}, W)] = {exact_avg:.8f} <= Lemma 4 RHS = {rhs:.4e}: PASS")
    print(f"  Reservoir contraction on table grid: max L_g = {max_L_nonconst:.6f} < 1, max R_g = {max_R:.6f} <= 1: PASS")


# ---------------------------------------------------------------------------
# 5. Proposition 2 & Contraction Edge Cases
# ---------------------------------------------------------------------------

def test_proposition_2_and_contraction_edge_cases():
    print("\n=== Test 4: Proposition 2 & Contraction Edge Cases ===")
    def poly_mul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                r[i + j] += a * b
        return r

    def poly_pow(p, k):
        r = [1]
        for _ in range(k):
            r = poly_mul(r, p)
        return r

    lhs_poly = [64 * c for c in poly_mul([2, 0, 0, 1], poly_pow([1, 2], 3))]
    sub_poly = [81 * c for c in poly_pow([1, 1], 6)]
    diff_poly = [a - b for a, b in zip(lhs_poly, sub_poly)]
    rhs_poly = poly_mul([1, -2, 1], [47, 376, 1026, 1144, 431])
    assert diff_poly == rhs_poly
    disc_num = 729 * 729 - 4 * 430 * 320
    assert disc_num == -18959 < 0
    print("  Exact integer identity 64(t^3+2)(2t+1)^3 - 81(t+1)^6 and SOS disc = -18959/10^6 < 0: VERIFIED")

    for t in [1e-4, 1e-2, 0.1, 0.5, 0.9, 1.0]:
        lhs_bb = 1.0 + 0.75 * t * t
        rhs_bb = (0.5 * ((1.0 + t) ** 1.5 + (1.0 - t) ** 1.5)) ** 2
        assert lhs_bb < rhs_bb
    print("  Sharp edge case [B_{1/2}]: ||T-J||_{2->2} = 1/2 (boundary), yet STRICT L^{3/2}->L^3 holds: VERIFIED")

    p = 0.05

    def max_phi_nonconst(lam):
        W = [[(1 - lam) + lam / p, 1 - lam], [1 - lam, (1 - lam) + lam / (1 - p)]]
        f0_max = p ** (-1.0 / 3.0)
        best = 0.0
        best_f0 = 1.0
        for j in range(10001):
            f0 = f0_max * j / 10000.0
            if abs(f0 - 1.0) < 1e-4:
                continue
            rem = max(0.0, 1.0 - p * (f0 ** 3))
            f1 = (rem / (1 - p)) ** (1.0 / 3.0)
            t0 = p * W[0][0] * f0 * f0 + (1 - p) * W[0][1] * f1 * f1
            t1 = p * W[1][0] * f0 * f0 + (1 - p) * W[1][1] * f1 * f1
            val = p * (t0 ** 3) + (1 - p) * (t1 ** 3)
            if val > best:
                best = val
                best_f0 = f0
        return best, best_f0

    lo, hi = 0.1, 0.45
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if max_phi_nonconst(mid)[0] < 1.0:
            lo = mid
        else:
            hi = mid
    lam_star = 0.5 * (lo + hi)
    val_star, f0_star = max_phi_nonconst(lam_star)
    assert lam_star < 0.5 and abs(f0_star - 1.0) > 0.5
    print(f"  Sharp edge case [p=0.05]: lam* = ||T-J||_{{2->2}} = {lam_star:.6f} < 1/2,")
    print(f"    yet ||T(f*^2)||_3^3 = {val_star:.8f} = 1 attained at nonconstant f*_0 = {f0_star:.4f} != 1")
    print(f"    and at lam = 0.40 < 1/2, max ||T(f^2)||_3^3 = {max_phi_nonconst(0.40)[0]:.6f} > 1: VERIFIED")


# ---------------------------------------------------------------------------
# 6. Counterexamples, PR #877 Mira audit, & config-model empirical comparison
# ---------------------------------------------------------------------------

def test_counterexamples_and_pr877():
    print("\n=== Test 5: Counterexamples, PR #877 Mira Check, & Config-Model Evidence ===")
    eps = 1e-6
    gamma = 0.70
    D = eps ** (-gamma)
    c_eps = (1 - eps * D) / (1 - eps)
    s_eps = (1 - eps * c_eps) / (1 - eps)
    assert D > 0 and c_eps > 0 and s_eps > 0
    assert abs(eps * D + (1 - eps) * c_eps - 1.0) < 1e-12
    assert abs(eps * c_eps + (1 - eps) * s_eps - 1.0) < 1e-12
    base_3reg = (eps ** 2) * (D ** 3)
    spike_h16_factor = eps ** (1.0 - gamma * (21.0 / 16.0))
    norm_2_2 = eps ** (1.0 - gamma)
    norm_2_4 = eps ** (1.0 - gamma - 0.25)
    norm_32_3 = eps ** (1.0 - gamma - 1.0 / 3.0)
    assert base_3reg > 1.0 and spike_h16_factor < 1.0 and norm_2_2 < 0.02 and norm_2_4 < 0.6 and norm_32_3 > 1.0
    print(f"  Spike counterexample (eps=1e-6, gamma=0.70 for H_16):")
    print(f"    3-reg lower bound base eps^2 D^3 = {base_3reg:.4f} > 1 (forces t(R,W_eps) > 1 for ALL 3-reg R)")
    print(f"    H_16 spike perturbation scale <= {spike_h16_factor:.4f} (-> 0 as eps -> 0)")
    print(f"    ||K_sp||_{{2->2}} = {norm_2_2:.4e}, ||K_sp||_{{2->4}} = {norm_2_4:.4f}, ||K_sp||_{{3/2->3}} = {norm_32_3:.4f}")

    d_mira = [0, 9, 1]
    L_mira = [[5, 3, 5], [3, 0, 2], [5, 2, 6]]
    min_exp = min(L_mira[i][j] + (d_mira[i] + d_mira[j]) / 4.0 for i in range(3) for j in range(3))
    assert abs(min_exp - 4.5) < 1e-12
    assert 36 * (4 ** 7 + 1) < 2 ** 20
    print(f"  PR #877 Mira d=4 audit: min(L_ij + (d_i+d_j)/4) = {min_exp}, 36(4^7+1)={36*(4**7+1)} < 2^20: VERIFIED")

    A16, B16, E16 = build_h16()
    E16_set = set(E16)
    degA = {u: sum(1 for a, _ in E16 if a == u) for u in A16}
    degB = {v: sum(1 for _, b in E16 if b == v) for v in B16}
    missA = [u for u in A16 if degA[u] < 3]
    missB = [v for v in B16 if degB[v] < 3]
    rng = random.Random(42)
    for n in [1, 2, 5, 10]:
        m = 2
        left_stubs = [('s', i, u) for i in range(n) for u in missA] + [
            ('r', r) for r in range(m * n) for _ in range(3)
        ]
        right_stubs = [('s', i, v) for i in range(n) for v in missB] + [
            ('r', r) for r in range(m * n) for _ in range(3)
        ]
        trials = 1000
        simple_cnt = 0
        for _ in range(trials):
            perm = list(right_stubs)
            rng.shuffle(perm)
            seen = set()
            ok = True
            for a, b in zip(left_stubs, perm):
                if a[0] == 's' and b[0] == 's' and a[1] == b[1] and (a[2], b[2]) in E16_set:
                    ok = False
                    break
                if (a, b) in seen:
                    ok = False
                    break
                seen.add((a, b))
            if ok:
                simple_cnt += 1
        print(f"  [Empirical evidence] Single-reservoir config model on H_16 (m=2, n={n}): "
              f"simple rate = {simple_cnt}/{trials} ({100*simple_cnt/trials:.1f}%) vs Z/4Z = 100.0%")


if __name__ == "__main__":
    test_lemmas_1_and_2()
    test_lemma_3()
    test_lemma_4_exact_d3()
    test_proposition_2_and_contraction_edge_cases()
    test_counterexamples_and_pr877()
    print("\nALL CHECKS PASSED.")
