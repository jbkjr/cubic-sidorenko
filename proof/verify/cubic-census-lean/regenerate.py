"""Rebuild and compare the certificate data. No generated proof is trusted by Lean."""
from itertools import combinations as pairs, permutations
from pathlib import Path

T = ['236', '123', '014', '124', '246', '015', '135', '356', '056', '046']
E = [tuple(sorted(map(int, set(a) & set(b)))) for a, b in pairs(T, 2) if len(set(a) & set(b)) == 2]
DOUBLE = [(0, 1), (0, 4), (2, 3), (2, 4), (3, 5), (5, 6)]
M = E + DOUBLE

ADJ_MASK = [0] * 7
for u, v in E:
    ADJ_MASK[u] |= 1 << v
    ADJ_MASK[v] |= 1 << u

MULT = [[0] * 7 for _ in range(7)]
for u, v in M:
    MULT[u][v] += 1
    MULT[v][u] += 1

EXCEP_MASKS = {
    (1 << 0) | (1 << 4),
    (1 << 2) | (1 << 3),
    (1 << 2) | (1 << 4),
    (1 << 3) | (1 << 5),
}


BRANCHES = [
    ([0, 0, 0], 1),
    ([0, 0, 1], 2),
    ([0, 1, 0], 2),
    ([0, 1, 1], 2),
    ([0, 1, 2, 0], 3),
    ([0, 1, 2, 1], 3),
    ([0, 1, 2, 2], 3),
    ([0, 1, 2, 3], 4),
]


def pair_idx(i: int, j: int) -> int:
    a, b = (i, j) if i < j else (j, i)
    return b * (b - 1) // 2 + a


def gen_rgs(k: int, next_id: int) -> list[list[int]]:
    if k == 0:
        return [[]]
    out = []
    for v in range(next_id + 1):
        n2 = next_id + 1 if v == next_id else next_id
        for rest in gen_rgs(k - 1, n2):
            out.append([v] + rest)
    return out


def is_conn_mask(m: int) -> bool:
    if m == 0:
        return True
    cur = m & -m
    for _ in range(6):
        add = 0
        for u in range(7):
            if cur & (1 << u):
                add |= ADJ_MASK[u]
        cur |= add & m
    return cur == m


def popcount7(m: int) -> int:
    return bin(m).count('1')


def lowest_bit7(m: int) -> int:
    return m & -m


def rgs_block_masks(r: list[int]) -> list[int]:
    n = max(r) + 1
    masks = [0] * n
    for u, b in enumerate(r):
        masks[b] |= 1 << u
    return masks


def rgs_anchor_idx(r: list[int]) -> int:
    masks = rgs_block_masks(r)
    return min(range(len(masks)), key=lambda i: (-popcount7(masks[i]), lowest_bit7(masks[i])))


def rgs_is_small(r: list[int]) -> bool:
    masks = rgs_block_masks(r)
    n = len(masks)
    return n <= 4 or (n == 5 and all(popcount7(m) <= 2 for m in masks))


def rgs_is_excep_pair(r: list[int]) -> bool:
    masks = rgs_block_masks(r)
    if len(masks) != 6:
        return False
    nonsing = [m for m in masks if popcount7(m) > 1]
    return len(nonsing) == 1 and nonsing[0] in EXCEP_MASKS


def rgs_weights(r: list[int]) -> dict[tuple[int, int], int]:
    n = max(r) + 1
    W = {(i, j): 0 for i in range(n) for j in range(i + 1, n)}
    for u in range(7):
        for v in range(u + 1, 7):
            if MULT[u][v]:
                a, b = r[u], r[v]
                if a != b:
                    if a > b:
                        a, b = b, a
                    W[(a, b)] += MULT[u][v]
    return W


def pack_w(n: int, W: dict[tuple[int, int], int]) -> int:
    val = 0
    for i in range(n):
        for j in range(i + 1, n):
            val |= W[(i, j)] << (8 * pair_idx(i, j))
    return val


def pack_ord(perm: tuple[int, ...]) -> int:
    val = 0
    for t, v in enumerate(perm):
        val |= v << (3 * t)
    return val


# Triangle propagation table
TRI_TAB = {}
for m1 in range(16):
    for m2 in range(16):
        for m3 in range(16):
            n1 = n2 = n3 = 0
            for a in range(4):
                if not (m1 & (1 << a)):
                    continue
                for b in range(4):
                    if not (m2 & (1 << b)):
                        continue
                    for c in range(4):
                        if not (m3 & (1 << c)):
                            continue
                        if a <= b + c and b <= a + c and c <= a + b:
                            n1 |= 1 << a
                            n2 |= 1 << b
                            n3 |= 1 << c
            TRI_TAB[(m1, m2, m3)] = (n1, n2, n3)


def getm(masks: dict[tuple[int, int], int], a: int, b: int) -> int:
    return masks[(a, b)] if a < b else masks[(b, a)]


def is_zero(m: int) -> bool:
    return m == 1


def is_le1(m: int) -> bool:
    return (m & 12) == 0


def is_le2(m: int) -> bool:
    return (m & 8) == 0


def is_pos(m: int) -> bool:
    return (m & 1) == 0


def is_ge2(m: int) -> bool:
    return (m & 3) == 0


def is_three(m: int) -> bool:
    return m == 8


def min_val(m: int) -> int:
    for v in range(4):
        if m & (1 << v):
            return v
    return 4


def w_lb(W: dict[tuple[int, int], int], masks: dict[tuple[int, int], int]) -> int:
    return sum(W[e] * min_val(m) for e, m in masks.items())


def cost_ub_witness(masks: dict[tuple[int, int], int], x: int, B: list[int]):
    for u in B:
        if is_zero(getm(masks, x, u)):
            return (0, 0, (u,))
    le1 = [u for u in B if is_le1(getm(masks, x, u))]
    le2 = [u for u in B if is_le2(getm(masks, x, u))]
    for u, v in pairs(le1, 2):
        if is_pos(getm(masks, u, v)):
            return (1, 1, (u, v))
    for y in le1:
        rel = [u for u in le2 if u != y and is_ge2(getm(masks, y, u))]
        for u, v in pairs(rel, 2):
            if is_pos(getm(masks, u, v)) and (
                is_three(getm(masks, y, u)) or is_three(getm(masks, y, v)) or is_three(getm(masks, u, v))
            ):
                return (1, 2, (y, u, v))
        if rel:
            return (2, 3, (y, rel[0]))
    if le1:
        return (3, 4, (le1[0],))
    for u, v, w in pairs(le2, 3):
        if is_pos(getm(masks, u, v)) and is_pos(getm(masks, u, w)) and is_pos(getm(masks, v, w)):
            if is_ge2(getm(masks, u, v)) or is_ge2(getm(masks, u, w)) or is_ge2(getm(masks, v, w)):
                return (3, 5, (u, v, w))
    for u, v in pairs(le2, 2):
        if is_pos(getm(masks, u, v)):
            return (4, 6, (u, v))
    if le2:
        return (5, 7, (le2[0],))
    return (6, 8, ())


def best_perm_witness(n: int, masks: dict[tuple[int, int], int]):
    dp = [100] * (1 << n)
    prev = [None] * (1 << n)
    for i in range(n):
        dp[1 << i] = 0
        prev[1 << i] = (0, i, None)
    for s in range(1, 1 << n):
        if dp[s] == 100:
            continue
        B = [i for i in range(n) if s & (1 << i)]
        for x in range(n):
            if not (s & (1 << x)):
                c, tag, args = cost_ub_witness(masks, x, B)
                if dp[s] + c < dp[s | (1 << x)]:
                    dp[s | (1 << x)] = dp[s] + c
                    prev[s | (1 << x)] = (s, x, (tag, args))
    order = []
    wits = []
    cur = (1 << n) - 1
    while cur:
        ps, x, wit = prev[cur]
        order.append(x)
        if wit is not None:
            wits.append(wit)
        cur = ps
    order.reverse()
    wits.reverse()
    # Pack ord and rul
    pos_of = {v: idx for idx, v in enumerate(order)}
    ord_pack = pack_ord(tuple(order))
    rul_pack = 0
    for step_idx, (tag, args) in enumerate(wits):
        ps = [pos_of[u] for u in args] + [0, 0, 0]
        step = tag | (ps[0] << 4) | (ps[1] << 7) | (ps[2] << 10)
        rul_pack |= step << (16 * step_idx)
    return dp[(1 << n) - 1], ord_pack, rul_pack


def propagate(n: int, masks: dict[tuple[int, int], int]):
    masks = dict(masks)
    steps = []
    changed = True
    while changed:
        changed = False
        for a, b, c in pairs(range(n), 3):
            m1, m2, m3 = masks[(a, b)], masks[(a, c)], masks[(b, c)]
            n1, n2, n3 = TRI_TAB[(m1, m2, m3)]
            if not (n1 and n2 and n3):
                return None, steps, (a, b, c)
            if (n1, n2, n3) != (m1, m2, m3):
                masks[(a, b)], masks[(a, c)], masks[(b, c)] = n1, n2, n3
                steps.append((a, b, c))
                changed = True
    return masks, steps, None


def is_princ_box(n: int, c_pack: int, can_princ: bool, masks: dict[tuple[int, int], int]) -> bool:
    if not can_princ:
        return False
    for i in range(n):
        for j in range(i + 1, n):
            bi = (c_pack >> i) & 1
            bj = (c_pack >> j) & 1
            if masks[(i, j)] != (1 << (bi + bj)):
                return False
    return True


def is_excep_box(n: int, W: dict[tuple[int, int], int], c_pack: int, is_excep_pair: bool,
                 masks: dict[tuple[int, int], int]) -> bool:
    if not is_excep_pair or n != 6 or (c_pack & 63) != 0:
        return False
    if w_lb(W, masks) != 38:
        return False
    for i in range(6):
        for j in range(i + 1, 6):
            exp = 4 if W[(i, j)] > 0 else 8
            if masks[(i, j)] != exp:
                return False
    for i in range(6):
        deg2 = sum(1 for j in range(6) if j != i and getm(masks, i, j) == 4)
        deg3 = sum(1 for j in range(6) if j != i and getm(masks, i, j) == 8)
        if deg2 != 4 or deg3 != 1:
            return False
    return True


def build_cert(n: int, W: dict[tuple[int, int], int], c_pack: int,
               can_princ: bool, is_excep_pair: bool,
               masks: dict[tuple[int, int], int]) -> str:
    if is_princ_box(n, c_pack, can_princ, masks):
        return 'P'
    if is_excep_box(n, W, c_pack, is_excep_pair, masks):
        return 'E'
    ub, ord_pack, rul_pack = best_perm_witness(n, masks)
    if 2 * ub < w_lb(W, masks):
        return f'(W {ord_pack} {rul_pack})'
    masks2, steps, fail_tri = propagate(n, masks)
    if masks2 is None:
        a, b, c = fail_tri
        res = f'(U {a} {b} {c})'
        for sa, sb, sc in reversed(steps):
            res = f'(N {sa} {sb} {sc} {res})'
        return res
    if steps:
        inner = build_cert(n, W, c_pack, can_princ, is_excep_pair, masks2)
        for sa, sb, sc in reversed(steps):
            inner = f'(N {sa} {sb} {sc} {inner})'
        return inner
    cands = [e for e, m in masks.items() if m & (m - 1)]
    assert cands, f'Stuck: n={n} W={W} c={c_pack} masks={masks}'
    e = max(cands, key=lambda e: (W[e], -bin(masks[e]).count('1')))
    m = masks[e]
    lo = m & -m
    hi = m ^ lo
    idx = pair_idx(e[0], e[1])
    nm1 = dict(masks)
    nm1[e] = lo
    nm2 = dict(masks)
    nm2[e] = hi
    c1 = build_cert(n, W, c_pack, can_princ, is_excep_pair, nm1)
    c2 = build_cert(n, W, c_pack, can_princ, is_excep_pair, nm2)
    return f'(S {idx} {lo} {hi} {c1} {c2})'


def wrap_expr(s: str, indent: str = '  ', max_len: int = 96) -> list[str]:
    """Break a Lean expression into lines <= max_len chars at spaces."""
    tokens = s.split(' ')
    lines = []
    cur = indent
    for tok in tokens:
        if cur == indent:
            cur = indent + tok
        elif len(cur) + 1 + len(tok) <= max_len:
            cur = cur + ' ' + tok
        else:
            lines.append(cur)
            cur = indent + '  ' + tok
    if cur.strip():
        lines.append(cur)
    return lines


def main(out_dir):
    wit_by_r = {}
    all_rgs7 = [[0] + rest for rest in gen_rgs(6, 1)]
    assert len(all_rgs7) == 877
    conn_rgs = [
        r for r in all_rgs7
        if 2 <= max(r) + 1 <= 6 and all(is_conn_mask(m) for m in rgs_block_masks(r))
    ]
    assert len(conn_rgs) == 548

    # Collect unique canonical weighted-cut problems and unique 39 domain patterns
    prob_index: dict[tuple, int] = {}
    prob_list: list[tuple] = []
    dom_index: dict[tuple[int, int], int] = {}
    dom_list: list[tuple[int, int]] = []
    map_entries: list[int] = []  # one packed Nat per (r in conn_rgs, valid cut c_pack)

    for r in conn_rgs:
        n = max(r) + 1
        masks_b = rgs_block_masks(r)
        anchor = rgs_anchor_idx(r)
        small = rgs_is_small(r)
        excep_pair = rgs_is_excep_pair(r)
        W = rgs_weights(r)
        ns = [1 if popcount7(m) > 1 else 0 for m in masks_b]
        cuts = [0] if not small else [c for c in range(1 << n) if not ((c >> anchor) & 1)]

        wit_by_r[tuple(r)] = []
        for c_pack in cuts:
            can_princ = not any(((c_pack >> i) & 1) and ns[i] for i in range(n))
            # Canonicalize weighted-cut problem (n, W, c, can_princ, excep_pair)
            flips = [False] if can_princ else [False, True]
            best_key = None
            best_wit = None
            for fl in flips:
                c_eff = c_pack ^ (((1 << n) - 1) if fl else 0)
                for perm in permutations(range(n)):
                    # perm[i] = old vertex corresponding to new vertex i
                    W2 = {(i, j): W[(min(perm[i], perm[j]), max(perm[i], perm[j]))]
                          for i in range(n) for j in range(i + 1, n)}
                    wp = pack_w(n, W2)
                    cp = sum((((c_eff >> perm[i]) & 1) << i) for i in range(n))
                    key = (n, wp, cp, can_princ, excep_pair)
                    if best_key is None or key < best_key:
                        best_key = key
                        best_wit = (perm, fl)
            if best_key not in prob_index:
                prob_index[best_key] = len(prob_list)
                prob_list.append(best_key)
            pid = prob_index[best_key]
            perm, fl = best_wit

            # Canonicalize unweighted domain pattern (n, domMask)
            best_dom = None
            best_dperm = None
            for perm2 in permutations(range(n)):
                dmask = 0
                for i in range(n):
                    for j in range(i + 1, n):
                        a, b = perm2[i], perm2[j]
                        w = W[(a, b) if a < b else (b, a)]
                        if w == 0:
                            m = 15
                        elif ((c_pack >> a) & 1) == ((c_pack >> b) & 1):
                            m = 4
                        else:
                            m = 10
                        dmask |= m << (4 * pair_idx(i, j))
                dkey = (n, dmask)
                if best_dom is None or dkey < best_dom:
                    best_dom = dkey
                    best_dperm = perm2
            if best_dom not in dom_index:
                dom_index[best_dom] = len(dom_list)
                dom_list.append(best_dom)
            did = dom_index[best_dom]

            packed = (
                pid
                | (pack_ord(perm) << 10)
                | ((1 if fl else 0) << 28)
                | (did << 29)
                | (pack_ord(best_dperm) << 35)
            )
            map_entries.append(packed)
            wit_by_r[tuple(r)].append(packed)

    print(f'Canonical probs: {len(prob_list)} | Domain patterns: {len(dom_list)} | Map entries: {len(map_entries)}')
    assert len(dom_list) == 39
    assert len(map_entries) == 3433

    # Build certificates for all canonical problems
    certs = []
    for n, wp, cp, can_princ, excep_pair in prob_list:
        W = {(i, j): (wp >> (8 * pair_idx(i, j))) & 255 for i in range(n) for j in range(i + 1, n)}
        masks = {}
        for i in range(n):
            for j in range(i + 1, n):
                if W[(i, j)] == 0:
                    masks[(i, j)] = 15
                elif ((cp >> i) & 1) == ((cp >> j) & 1):
                    masks[(i, j)] = 4
                else:
                    masks[(i, j)] = 10
        certs.append(build_cert(n, W, cp, can_princ, excep_pair, masks))

    assert len(prob_list) == 765

    # Write CertData0..3.lean (4 files, small chunks <= 120 lines per declaration!)
    num_files = 4
    per_file = (len(prob_list) + num_files - 1) // num_files
    for fi in range(num_files):
        lo = fi * per_file
        hi = min(len(prob_list), (fi + 1) * per_file)
        sub_indices = list(range(lo, hi))
        lines = [
            'import Mm.CubicCensus.Kernel',
            '',
            f'/-! Verified branch-and-bound certificates (part {fi}, problems {lo}..{hi - 1}). -/',
            '',
            'namespace CubicCensus',
            'open Cert',
            '',
        ]
        # Group into chunks of ~10-20 problems keeping each declaration < 120 lines!
        chunks = []
        cur_chunk = []
        cur_lines = 0
        for idx in sub_indices:
            n, wp, cp, can_princ, excep_pair = prob_list[idx]
            cp_str = 'true' if can_princ else 'false'
            ex_str = 'true' if excep_pair else 'false'
            prob_str = f'⟨{n}, {wp}, {cp}, {cp_str}, {ex_str}⟩'
            entry_str = f'({prob_str}, {certs[idx]})'
            wlines = wrap_expr(entry_str, indent='  ', max_len=94)
            if cur_chunk and (cur_lines + len(wlines) > 100 or len(cur_chunk) >= 24):
                chunks.append(cur_chunk)
                cur_chunk = []
                cur_lines = 0
            cur_chunk.append((idx, prob_str, wlines))
            cur_lines += len(wlines)
        if cur_chunk:
            chunks.append(cur_chunk)

        chunk_names = []
        for ci, ch in enumerate(chunks):
            cname = f'certChunk{fi}_{ci}'
            chunk_names.append(cname)
            lines.append(f'private def {cname} : List (CanonProb × Cert) := [')
            for j, (_, _, wlines) in enumerate(ch):
                if j + 1 < len(ch):
                    wlines = list(wlines)
                    wlines[-1] = wlines[-1] + ','
                lines.extend(wlines)
            lines.append(']')
            lines.append('')
            lines.append(f'private theorem check_{cname} :')
            lines.append(f'    {cname}.all (fun e => checkCanonProb e.1 e.2) = true := by decide')
            lines.append('')

        # Export list of CanonProbs for this file + soundness lemma
        lines.append(f'/-- Canonical problems verified in part {fi}. -/')
        lines.append(f'def probsPart{fi} : List CanonProb :=')
        expr = ' ++ '.join(f'({cn}.map Prod.fst)' for cn in chunk_names)
        lines.extend(wrap_expr(expr, indent='  ', max_len=94))
        lines.append('')
        lines.append(f'theorem probsPart{fi}_ok :')
        lines.append(f'    ∀ p ∈ probsPart{fi}, ∃ cert : Cert, checkCanonProb p cert = true := by')
        lines.append(f'  intro p hp')
        lines.append(f'  unfold probsPart{fi} at hp')
        lines.append(f'  simp only [List.mem_append, List.mem_map, or_assoc] at hp')
        # Build nested rcases / destructuring
        def emit_dispatch(names, depth=0):
            if len(names) == 1:
                cn = names[0]
                return [
                    f'  rcases hp with ⟨⟨q, cert⟩, hmem, rfl⟩',
                    f'  exact ⟨cert, List.all_eq_true.mp check_{cn} _ hmem⟩',
                ]
            # List.mem_append associates left-to-right: (((a ++ b) ++ c) ++ d)
            # Wait: `++` is RIGHT associative in Lean 4!
            res = []
            for k, cn in enumerate(names):
                if k + 1 < len(names):
                    res.append('  rcases hp with ⟨⟨q, cert⟩, hmem, rfl⟩ | hp')
                    res.append(f'  · exact ⟨cert, List.all_eq_true.mp check_{cn} _ hmem⟩')
                else:
                    res.append('  rcases hp with ⟨⟨q, cert⟩, hmem, rfl⟩')
                    res.append(f'  exact ⟨cert, List.all_eq_true.mp check_{cn} _ hmem⟩')
            return res
        lines.extend(emit_dispatch(chunk_names))
        lines.append('')
        lines.append('end CubicCensus')
        lines.append('')
        out_path = out_dir / f'CertData{fi}.lean'
        out_path.write_text('\n'.join(lines))
        print(f'Wrote {out_path.name}: {len(lines)} lines, {len(chunks)} chunks, {len(sub_indices)} probs')

    # Group witnesses per branch: List (List Nat) matching connB{bi} partition-by-partition!
    # Every connB{bi} has <= 110 partitions, and each partition has <= 16 cuts!
    # ZERO flat lists > 110 elements!!
    mlines = [
        'import Mm.CubicCensus.CertData0',
        'import Mm.CubicCensus.CertData1',
        'import Mm.CubicCensus.CertData2',
        'import Mm.CubicCensus.CertData3',
        '',
        '/-! Unweighted domain catalog (39 entries) and per-branch packed witness tables',
        'matching the 8 RGS branches (each list length ≤ 110, every inner list length ≤ 16). -/',
        '',
        'namespace CubicCensus',
        '',
        '/-- All 39 unweighted domain patterns `(n, initMasks)` up to vertex permutation. -/',
        'def domainPatterns : List (Nat × Nat) := [',
    ]
    for i, (n, dm) in enumerate(dom_list):
        comma = ',' if i + 1 < len(dom_list) else ''
        mlines.append(f'  ({n}, {dm}){comma}')
    mlines.append(']')
    mlines.append('')

    def emit_nested(name: str, lists: list[list[int]]):
        mlines.append(f'def {name} : List (List Nat) := [')
        for idx, ws in enumerate(lists):
            comma = ',' if idx + 1 < len(lists) else ''
            inner = ', '.join(str(x) for x in ws)
            s = f'  [{inner}]{comma}'
            if len(s) <= 96:
                mlines.append(s)
            else:
                mlines.append('  [')
                row = []
                for j, x in enumerate(ws):
                    tok = str(x) + (',' if j + 1 < len(ws) else '')
                    if row and len('    ' + ' '.join(row) + ' ' + tok) > 96:
                        mlines.append('    ' + ' '.join(row))
                        row = [tok]
                    else:
                        row.append(tok)
                if row:
                    mlines.append('    ' + ' '.join(row))
                mlines.append(f'  ]{comma}')
        mlines.append(']')
        mlines.append('')

    for bi, (pref, nid) in enumerate(BRANCHES):
        br_rgs = [pref + rest for rest in gen_rgs(7 - len(pref), nid)]
        br_conn = [
            r for r in br_rgs
            if 2 <= max(r) + 1 <= 6 and all(is_conn_mask(m) for m in rgs_block_masks(r))
        ]
        nested = [wit_by_r[tuple(r)] for r in br_conn]
        # Keep each declaration <= 150 lines by splitting branches with > 40 partitions into a/b!
        if len(nested) <= 35:
            emit_nested(f'mapBranch{bi}', nested)
        else:
            step = 35
            parts = []
            for si, start in enumerate(range(0, len(nested), step)):
                sname = f'mapBranch{bi}_{si}'
                parts.append(sname)
                emit_nested(sname, nested[start:start + step])
            mlines.append(f'def mapBranch{bi} : List (List Nat) := ' + ' ++ '.join(parts))
            mlines.append('')

    mlines.append('end CubicCensus')
    mlines.append('')
    (out_dir / 'MapData.lean').write_text('\n'.join(mlines))

if __name__ == '__main__':
    import tempfile
    if not __debug__:
        raise RuntimeError('enable assertions')
    source = Path(__file__).resolve().parents[2] / 'lean/mm/Mm/CubicCensus'
    with tempfile.TemporaryDirectory() as td:
        main(Path(td))
        for stem in ['CertData0', 'CertData1', 'CertData2', 'CertData3', 'MapData']:
            filename = stem + '.lean'
            assert (Path(td)/filename).read_bytes() == (source/filename).read_bytes(), filename
            print('PASS exact regeneration',filename)
