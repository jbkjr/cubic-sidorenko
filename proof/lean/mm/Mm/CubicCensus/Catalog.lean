import Mm.CubicCensus.Geometry
import Mm.CubicCensus.MapData

/-!
Restricted-growth-string (RGS) enumeration of all 877 set partitions of `Fin 7`
split across 8 shallow branches (every list length ≤ 151), completeness for
arbitrary maps `φ : Fin 7 → Fin n`, exact partition counts (`877` total;
`52, 191, 205, 55, 30, 15` connected), and kernel verification of all 3,433
`(partition, cut)` witness mappings to `probsPart0..3` and `domainPatterns`.
-/

namespace CubicCensus

/-! ### Fast O(log N) binary trie lookup for kernel reduction -/

/-- Binary trie indexed by LSB-first bits of a natural number. -/
inductive Trie (α : Type) where
  | empty : Trie α
  | tip (v : α) : Trie α
  | branch (l r : Trie α) : Trie α

/-- Split a list into even-indexed and odd-indexed elements. -/
def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitEvenOdd rest
    (a :: p.1, b :: p.2)

/-- Build a depth-`d` binary trie from a list. -/
def trieOfListAux {α : Type} : Nat → List α → Trie α
  | 0, x :: _ => .tip x
  | 0, [] => .empty
  | _ + 1, [] => .empty
  | d + 1, l =>
    let p := splitEvenOdd l
    .branch (trieOfListAux d p.1) (trieOfListAux d p.2)

/-- Look up index `k` in a binary trie. -/
def trieGet {α : Type} : Trie α → Nat → Option α
  | .empty, _ => none
  | .tip v, _ => some v
  | .branch l r, k =>
    if k &&& 1 == 0 then trieGet l (k >>> 1) else trieGet r (k >>> 1)

private lemma splitEvenOdd_mem {α : Type} {l : List α} {x : α} :
    (x ∈ (splitEvenOdd l).1 ∨ x ∈ (splitEvenOdd l).2) → x ∈ l := by
  induction l using splitEvenOdd.induct with
  | case1 => simp [splitEvenOdd]
  | case2 a => simp [splitEvenOdd]
  | case3 a b rest ih =>
    unfold splitEvenOdd
    intro h
    rcases h with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (ih (Or.inl h1')))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact List.mem_cons_of_mem a (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (ih (Or.inr h2')))

theorem trieGet_mem {α : Type} :
    ∀ (d : Nat) (l : List α) (k : Nat) (v : α),
      trieGet (trieOfListAux d l) k = some v → v ∈ l
  | 0, [], _, _, h => by simp [trieOfListAux, trieGet] at h
  | 0, x :: _, _, v, h => by
    simp only [trieOfListAux, trieGet, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self ..
  | d + 1, [], _, _, h => by simp [trieOfListAux, trieGet] at h
  | d + 1, _ :: _, k, v, h => by
    simp only [trieOfListAux, trieGet] at h
    split at h
    · exact splitEvenOdd_mem (Or.inl (trieGet_mem d _ _ v h))
    · exact splitEvenOdd_mem (Or.inr (trieGet_mem d _ _ v h))

private lemma splitEvenOdd_map {α β : Type} (f : α → β) (l : List α) :
    splitEvenOdd (l.map f) = ((splitEvenOdd l).1.map f, (splitEvenOdd l).2.map f) := by
  induction l using splitEvenOdd.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b rest ih =>
    simp only [List.map_cons, splitEvenOdd, ih]

theorem trieGet_map {α β : Type} (f : α → β) :
    ∀ (d : Nat) (l : List α) (k : Nat),
      trieGet (trieOfListAux d (l.map f)) k = (trieGet (trieOfListAux d l) k).map f
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | d + 1, a :: rest, k => by
    simp only [List.map_cons, trieOfListAux, trieGet]
    have hsp := splitEvenOdd_map f (a :: rest)
    simp only [List.map_cons] at hsp
    rw [hsp]
    split
    · exact trieGet_map f d (splitEvenOdd (a :: rest)).1 (k >>> 1)
    · exact trieGet_map f d (splitEvenOdd (a :: rest)).2 (k >>> 1)

/-- Four-shard trie lookup across `probsPart0..3` (192, 192, 192, 189 items). -/
structure ProbTries where
  t0 : Trie CanonProb
  t1 : Trie CanonProb
  t2 : Trie CanonProb
  t3 : Trie CanonProb

def mkProbTries : ProbTries :=
  ⟨trieOfListAux 8 probsPart0, trieOfListAux 8 probsPart1,
   trieOfListAux 8 probsPart2, trieOfListAux 8 probsPart3⟩

def probTriesGet (pt : ProbTries) (pid : Nat) : Option CanonProb :=
  if pid < 192 then trieGet pt.t0 pid
  else if pid < 384 then trieGet pt.t1 (pid - 192)
  else if pid < 576 then trieGet pt.t2 (pid - 384)
  else trieGet pt.t3 (pid - 576)

theorem probTriesGet_ok {pid : Nat} {p : CanonProb}
    (h : probTriesGet mkProbTries pid = some p) :
    ∃ cert : Cert, checkCanonProb p cert = true := by
  unfold probTriesGet mkProbTries at h
  split at h
  · exact probsPart0_ok p (trieGet_mem 8 probsPart0 _ p h)
  · split at h
    · exact probsPart1_ok p (trieGet_mem 8 probsPart1 _ p h)
    · split at h
      · exact probsPart2_ok p (trieGet_mem 8 probsPart2 _ p h)
      · exact probsPart3_ok p (trieGet_mem 8 probsPart3 _ p h)

/-! ### 8-branch RGS generation of all 877 set partitions of `Fin 7` -/

/-- Generate all restricted growth suffixes of length `k` with `nextId` blocks used so far. -/
def genRGS : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, nextId =>
    (List.range (nextId + 1)).flatMap (fun v =>
      let next' := if v == nextId then nextId + 1 else nextId
      (genRGS k next').map (fun rest => v :: rest))

/-- The 8 shallow prefix branches partitioning `allRGS7` (each length ≤ 151). -/
def rgsB0 : List (List Nat) := (genRGS 4 1).map (fun r => 0 :: 0 :: 0 :: r)
def rgsB1 : List (List Nat) := (genRGS 4 2).map (fun r => 0 :: 0 :: 1 :: r)
def rgsB2 : List (List Nat) := (genRGS 4 2).map (fun r => 0 :: 1 :: 0 :: r)
def rgsB3 : List (List Nat) := (genRGS 4 2).map (fun r => 0 :: 1 :: 1 :: r)
def rgsB4 : List (List Nat) := (genRGS 3 3).map (fun r => 0 :: 1 :: 2 :: 0 :: r)
def rgsB5 : List (List Nat) := (genRGS 3 3).map (fun r => 0 :: 1 :: 2 :: 1 :: r)
def rgsB6 : List (List Nat) := (genRGS 3 3).map (fun r => 0 :: 1 :: 2 :: 2 :: r)
def rgsB7 : List (List Nat) := (genRGS 3 4).map (fun r => 0 :: 1 :: 2 :: 3 :: r)

/-- All 877 restricted growth strings of length 7, assembled from the 8 branches. -/
def allRGS7 : List (List Nat) :=
  rgsB0 ++ rgsB1 ++ rgsB2 ++ rgsB3 ++ rgsB4 ++ rgsB5 ++ rgsB6 ++ rgsB7

/-- Number of blocks of a nonempty RGS `r` (`1 + max r`). -/
def rgsNumBlocks (r : List Nat) : Nat :=
  r.foldl max 0 + 1

/-- 7-bit mask of faces belonging to block `b` of RGS `r`. -/
def rgsBlockMask (r : List Nat) (b : Nat) : Nat :=
  (List.range 7).foldl (fun acc u => if r.getD u 7 == b then acc ||| (1 <<< u) else acc) 0

/-- 7-bit popcount helper. -/
def pop7 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0)

/-- Whether all blocks of `r` are connected in `T`. -/
def rgsAllConn (r : List Nat) : Bool :=
  (List.range (rgsNumBlocks r)).all (fun b => isConnMask (rgsBlockMask r b))

/-- Filter predicate for connected 2..6-block RGS strings. -/
def isConn26 (r : List Nat) : Bool :=
  let n := rgsNumBlocks r
  2 ≤ n && n ≤ 6 && rgsAllConn r

def connB0 : List (List Nat) := rgsB0.filter isConn26
def connB1 : List (List Nat) := rgsB1.filter isConn26
def connB2 : List (List Nat) := rgsB2.filter isConn26
def connB3 : List (List Nat) := rgsB3.filter isConn26
def connB4 : List (List Nat) := rgsB4.filter isConn26
def connB5 : List (List Nat) := rgsB5.filter isConn26
def connB6 : List (List Nat) := rgsB6.filter isConn26
def connB7 : List (List Nat) := rgsB7.filter isConn26

/-- All 548 connected 2..6-block RGS strings. -/
def connRGS : List (List Nat) :=
  connB0 ++ connB1 ++ connB2 ++ connB3 ++ connB4 ++ connB5 ++ connB6 ++ connB7

/-- Canonical anchor block index of `r` (largest block, tie-breaking by smallest min face). -/
def rgsAnchorIdx (r : List Nat) : Nat :=
  let n := rgsNumBlocks r
  (List.range n).foldl
    (fun best i =>
      let mb := rgsBlockMask r best
      let mi := rgsBlockMask r i
      let cb := pop7 mb
      let ci := pop7 mi
      if ci > cb || (ci == cb && lowestBit7 mi < lowestBit7 mb) then i else best)
    0

/-- Whether `r` satisfies the smallness predicate of §2. -/
def rgsIsSmall (r : List Nat) : Bool :=
  let n := rgsNumBlocks r
  n ≤ 4 || (n == 5 && (List.range n).all (fun b => pop7 (rgsBlockMask r b) ≤ 2))

/-- Whether `r` has 6 blocks and its unique 2-element block is in `{04, 23, 24, 35}`. -/
def rgsIsExcepPair (r : List Nat) : Bool :=
  rgsNumBlocks r == 6 &&
  (List.range 6).any (fun b =>
    let m := rgsBlockMask r b
    m == 17 || m == 12 || m == 20 || m == 40)

/-- Packed interpart weight `WPack` of RGS `r` in `T'` (summing the 15 edges of `T'`). -/
def rgsWPack (r : List Nat) : Nat :=
  let b0 := r.getD 0 7
  let b1 := r.getD 1 7
  let b2 := r.getD 2 7
  let b3 := r.getD 3 7
  let b4 := r.getD 4 7
  let b5 := r.getD 5 7
  let b6 := r.getD 6 7
  let addE (acc a b w : Nat) : Nat := if a == b then acc else acc + (w <<< (8 * pairIdx a b))
  let s := addE 0 b0 b1 2
  let s := addE s b0 b4 2
  let s := addE s b0 b5 1
  let s := addE s b0 b6 1
  let s := addE s b1 b2 1
  let s := addE s b1 b3 1
  let s := addE s b1 b4 1
  let s := addE s b1 b5 1
  let s := addE s b2 b3 2
  let s := addE s b2 b4 2
  let s := addE s b2 b6 1
  let s := addE s b3 b5 2
  let s := addE s b3 b6 1
  let s := addE s b4 b6 1
  addE s b5 b6 2

/-- Canonical list of cut-bit assignments `cPack` for `r`. -/
def rgsCuts (r : List Nat) : List Nat :=
  if rgsIsSmall r then
    let n := rgsNumBlocks r
    let anc := rgsAnchorIdx r
    (List.range (1 <<< n)).filter (fun c => !c.testBit anc)
  else [0]

/-- Bitmask of block indices `i < rgsNumBlocks r` of cardinality `≥ 2`. -/
def rgsNonSingleMask (r : List Nat) : Nat :=
  (List.range (rgsNumBlocks r)).foldl
    (fun acc i => if 1 < pop7 (rgsBlockMask r i) then acc ||| (1 <<< i) else acc)
    0

/-- Whether cut `cPack` on `r` vanishes on every nonsingleton block (`canPrinc`). -/
def rgsCanPrinc (r : List Nat) (cPack : Nat) : Bool :=
  (cPack &&& rgsNonSingleMask r) == 0

/-- Permute packed weights `WPack` via `ord`. -/
def permWPack (n WPack ord : Nat) : Nat :=
  (List.range n).foldl
    (fun acc j =>
      (List.range j).foldl
        (fun acc2 i =>
          let oi := ordAt ord i
          let oj := ordAt ord j
          acc2 ||| (getW WPack oi oj <<< (8 * pairIdx i j)))
        acc)
    0

/-- Permute and optionally flip cut bits `cPack` via `ord` and `flipBit`. -/
def permCPack (n cPack ord : Nat) (flipBit : Bool) : Nat :=
  (List.range n).foldl
    (fun acc i =>
      let b := cPack.testBit (ordAt ord i)
      let b' := if flipBit then !b else b
      if b' then acc ||| (1 <<< i) else acc)
    0

/-- Permute a 4-bit-packed domain mask via `ord`. -/
def permDomMask (n domMask ord : Nat) : Nat :=
  (List.range n).foldl
    (fun acc j =>
      (List.range j).foldl
        (fun acc2 i =>
          let oi := ordAt ord i
          let oj := ordAt ord j
          setMaskIdx acc2 (pairIdx i j) (getMask domMask oi oj))
        acc)
    0

/-- Check one packed witness `wit` given precomputed `(n, wp, nsMask, ex)` of partition `r`. -/
def checkMapEntryPre (pt : ProbTries) (dt : Trie (Nat × Nat))
    (n wp nsMask : Nat) (ex : Bool) (cPack wit : Nat) : Bool :=
  let cp := (cPack &&& nsMask) == 0
  let pid := wit &&& 1023
  let permOrd := (wit >>> 10) &&& 262143
  let flipBit := ((wit >>> 28) &&& 1) == 1
  let did := (wit >>> 29) &&& 63
  let domPerm := (wit >>> 35) &&& 262143
  let probOk :=
    checkOrdPerm n permOrd && (!flipBit || !cp) &&
    match probTriesGet pt pid with
    | none => false
    | some p =>
      p.n == n &&
      p.wPack == permWPack n wp permOrd &&
      p.cPack == permCPack n cPack permOrd flipBit &&
      p.canPrinc == cp &&
      p.isExcepPair == ex
  let domOk :=
    checkOrdPerm n domPerm &&
    match trieGet dt did with
    | none => false
    | some (dn, dm) =>
      dn == n &&
      dm == permDomMask n (initMasksOf n wp cPack) domPerm
  probOk && domOk

/-- Check one packed witness `wit` for `(r, cPack)` against `ProbTries` and `domTrie`. -/
def checkMapEntry (pt : ProbTries) (dt : Trie (Nat × Nat))
    (r : List Nat) (cPack wit : Nat) : Bool :=
  checkMapEntryPre pt dt (rgsNumBlocks r) (rgsWPack r) (rgsNonSingleMask r)
    (rgsIsExcepPair r) cPack wit

/-- Check all cuts of one partition `r` against its witness list `ws`. -/
def checkPartWits (pt : ProbTries) (dt : Trie (Nat × Nat))
    (r : List Nat) (ws : List Nat) : Bool :=
  let cuts := rgsCuts r
  let n := rgsNumBlocks r
  let wp := rgsWPack r
  let nsMask := rgsNonSingleMask r
  let ex := rgsIsExcepPair r
  cuts.length == ws.length &&
  (cuts.zip ws).all (fun p => checkMapEntryPre pt dt n wp nsMask ex p.1 p.2)

/-- Check one branch of connected partitions against its nested witness list. -/
def checkBranchWits (cb : List (List Nat)) (wb : List (List Nat)) : Bool :=
  let pt := mkProbTries
  let dt := trieOfListAux 6 domainPatterns
  cb.length == wb.length &&
  (cb.zip wb).all (fun e => checkPartWits pt dt e.1 e.2)

/-- Check a slice `[lo, hi)` of one branch (keeps every heartbeat tiny). -/
def checkBranchSlice (cb : List (List Nat)) (wb : List (List Nat)) (lo hi : Nat) : Bool :=
  let pt := mkProbTries
  let dt := trieOfListAux 6 domainPatterns
  ((cb.zip wb).drop lo |>.take (hi - lo)).all (fun e => checkPartWits pt dt e.1 e.2)

/-! ### Branch-wise kernel checks (every list length ≤ 151) -/

private lemma length_eq_foldl {α : Type*} (l : List α) :
    l.length = l.foldl (fun n _ => n + 1) 0 := by
  have haux : ∀ (xs : List α) (acc : Nat), xs.foldl (fun n _ => n + 1) acc = acc + xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons _ rest ih => intro acc; simp only [List.foldl_cons, ih, List.length_cons]; omega
  simp [haux l 0]

private def countRGS : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, nextId => nextId * countRGS k nextId + countRGS k (nextId + 1)

private lemma genRGS_length : ∀ (k nextId : Nat), (genRGS k nextId).length = countRGS k nextId
  | 0, _ => rfl
  | k + 1, nextId => by
    unfold genRGS countRGS
    rw [List.length_flatMap, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.length_map, beq_self_eq_true, ↓reduceIte, genRGS_length k (nextId + 1)]
    have hpre : ((List.range nextId).map (fun v =>
        (genRGS k (if v == nextId then nextId + 1 else nextId)).length)).sum =
        nextId * countRGS k nextId := by
      have hmap : (List.range nextId).map (fun v =>
          (genRGS k (if v == nextId then nextId + 1 else nextId)).length) =
          List.replicate nextId (countRGS k nextId) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
          have hne : (i == nextId) = false := beq_false_of_ne (by simp at h1; omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact genRGS_length k nextId
      rw [hmap, List.sum_replicate, smul_eq_mul]
    rw [hpre]

theorem allRGS7_length : allRGS7.length = 877 := by
  unfold allRGS7 rgsB0 rgsB1 rgsB2 rgsB3 rgsB4 rgsB5 rgsB6 rgsB7
  simp only [List.length_append, List.length_map, genRGS_length]
  decide

private lemma genRGS_nodup : ∀ (k nextId : Nat), (genRGS k nextId).Nodup
  | 0, _ => List.nodup_singleton []
  | k + 1, nextId => by
    unfold genRGS
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro v _
      exact (genRGS_nodup k _).map (fun _ _ h => List.cons.inj h |>.2)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.getElem_range, List.getElem_range]
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨_, _, heq⟩
      have hval := (List.cons.inj heq).1
      omega

private theorem branch_nodup :
    rgsB0.Nodup ∧ rgsB1.Nodup ∧ rgsB2.Nodup ∧ rgsB3.Nodup ∧
    rgsB4.Nodup ∧ rgsB5.Nodup ∧ rgsB6.Nodup ∧ rgsB7.Nodup := by
  have cons_inj : ∀ (a : Nat), Function.Injective (fun l : List Nat => a :: l) :=
    fun _ _ _ h => (List.cons.inj h).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (genRGS_nodup 4 1).map (fun _ _ h => cons_inj 0 (cons_inj 0 (cons_inj 0 h)))
  · exact (genRGS_nodup 4 2).map (fun _ _ h => cons_inj 1 (cons_inj 0 (cons_inj 0 h)))
  · exact (genRGS_nodup 4 2).map (fun _ _ h => cons_inj 0 (cons_inj 1 (cons_inj 0 h)))
  · exact (genRGS_nodup 4 2).map (fun _ _ h => cons_inj 1 (cons_inj 1 (cons_inj 0 h)))
  · exact (genRGS_nodup 3 3).map (fun _ _ h => cons_inj 0 (cons_inj 2 (cons_inj 1 (cons_inj 0 h))))
  · exact (genRGS_nodup 3 3).map (fun _ _ h => cons_inj 1 (cons_inj 2 (cons_inj 1 (cons_inj 0 h))))
  · exact (genRGS_nodup 3 3).map (fun _ _ h => cons_inj 2 (cons_inj 2 (cons_inj 1 (cons_inj 0 h))))
  · exact (genRGS_nodup 3 4).map (fun _ _ h => cons_inj 3 (cons_inj 2 (cons_inj 1 (cons_inj 0 h))))

private lemma branch_disjoint {l₁ l₂ : List (List Nat)} (p₁ p₂ : List Nat)
    (hne : ∀ a b, p₁ ++ a ≠ p₂ ++ b)
    (h1 : ∀ r ∈ l₁, ∃ rest, r = p₁ ++ rest)
    (h2 : ∀ r ∈ l₂, ∃ rest, r = p₂ ++ rest) :
    ∀ x ∈ l₁, x ∉ l₂ := by
  intro x hx1 hx2
  rcases h1 x hx1 with ⟨a, rfl⟩
  rcases h2 _ hx2 with ⟨b, heq⟩
  exact hne a b heq

theorem allRGS7_nodup : allRGS7.Nodup := by
  have ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := branch_nodup
  have p0 : ∀ r ∈ rgsB0, ∃ s, r = [0, 0, 0] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have p1 : ∀ r ∈ rgsB1, ∃ s, r = [0, 0, 1] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have p2 : ∀ r ∈ rgsB2, ∃ s, r = [0, 1, 0] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have p3 : ∀ r ∈ rgsB3, ∃ s, r = [0, 1, 1] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have p4 : ∀ r ∈ rgsB4, ∃ s, r = [0, 1, 2, 0] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have p5 : ∀ r ∈ rgsB5, ∃ s, r = [0, 1, 2, 1] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have p6 : ∀ r ∈ rgsB6, ∃ s, r = [0, 1, 2, 2] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have p7 : ∀ r ∈ rgsB7, ∃ s, r = [0, 1, 2, 3] ++ s := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have disj : ∀ (l₁ l₂ : List (List Nat)) (p₁ p₂ : List Nat),
      (∀ s t, p₁ ++ s ≠ p₂ ++ t) →
      (∀ r ∈ l₁, ∃ s, r = p₁ ++ s) →
      (∀ r ∈ l₂, ∃ s, r = p₂ ++ s) →
      ∀ x ∈ l₁, x ∉ l₂ :=
    fun _ _ p₁ p₂ h h1 h2 => branch_disjoint p₁ p₂ h h1 h2
  have nd_app : ∀ {l₁ l₂ : List (List Nat)}, l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup :=
    fun h1 h2 hd =>
      List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hEq => by subst hEq; exact hd a ha hb⟩
  unfold allRGS7
  refine nd_app (nd_app (nd_app (nd_app (nd_app (nd_app (nd_app d0 d1 ?_) d2 ?_) d3 ?_) d4 ?_)
    d5 ?_) d6 ?_) d7 ?_
  · exact disj _ _ [0, 0, 0] [0, 0, 1] (fun s t h => by simp at h) p0 p1
  · intro x hx; simp only [List.mem_append] at hx
    rcases hx with h | h
    · exact disj _ _ [0, 0, 0] [0, 1, 0] (fun s t h => by simp at h) p0 p2 x h
    · exact disj _ _ [0, 0, 1] [0, 1, 0] (fun s t h => by simp at h) p1 p2 x h
  · intro x hx; simp only [List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact disj _ _ [0, 0, 0] [0, 1, 1] (fun s t h => by simp at h) p0 p3 x h
    · exact disj _ _ [0, 0, 1] [0, 1, 1] (fun s t h => by simp at h) p1 p3 x h
    · exact disj _ _ [0, 1, 0] [0, 1, 1] (fun s t h => by simp at h) p2 p3 x h
  · intro x hx; simp only [List.mem_append] at hx
    rcases hx with ((h | h) | h) | h
    · exact disj _ _ [0, 0, 0] [0, 1, 2, 0] (fun s t h => by simp at h) p0 p4 x h
    · exact disj _ _ [0, 0, 1] [0, 1, 2, 0] (fun s t h => by simp at h) p1 p4 x h
    · exact disj _ _ [0, 1, 0] [0, 1, 2, 0] (fun s t h => by simp at h) p2 p4 x h
    · exact disj _ _ [0, 1, 1] [0, 1, 2, 0] (fun s t h => by simp at h) p3 p4 x h
  · intro x hx; simp only [List.mem_append] at hx
    rcases hx with (((h | h) | h) | h) | h
    · exact disj _ _ [0, 0, 0] [0, 1, 2, 1] (fun s t h => by simp at h) p0 p5 x h
    · exact disj _ _ [0, 0, 1] [0, 1, 2, 1] (fun s t h => by simp at h) p1 p5 x h
    · exact disj _ _ [0, 1, 0] [0, 1, 2, 1] (fun s t h => by simp at h) p2 p5 x h
    · exact disj _ _ [0, 1, 1] [0, 1, 2, 1] (fun s t h => by simp at h) p3 p5 x h
    · exact disj _ _ [0, 1, 2, 0] [0, 1, 2, 1] (fun s t h => by simp at h) p4 p5 x h
  · intro x hx; simp only [List.mem_append] at hx
    rcases hx with ((((h | h) | h) | h) | h) | h
    · exact disj _ _ [0, 0, 0] [0, 1, 2, 2] (fun s t h => by simp at h) p0 p6 x h
    · exact disj _ _ [0, 0, 1] [0, 1, 2, 2] (fun s t h => by simp at h) p1 p6 x h
    · exact disj _ _ [0, 1, 0] [0, 1, 2, 2] (fun s t h => by simp at h) p2 p6 x h
    · exact disj _ _ [0, 1, 1] [0, 1, 2, 2] (fun s t h => by simp at h) p3 p6 x h
    · exact disj _ _ [0, 1, 2, 0] [0, 1, 2, 2] (fun s t h => by simp at h) p4 p6 x h
    · exact disj _ _ [0, 1, 2, 1] [0, 1, 2, 2] (fun s t h => by simp at h) p5 p6 x h
  · intro x hx; simp only [List.mem_append] at hx
    rcases hx with (((((h | h) | h) | h) | h) | h) | h
    · exact disj _ _ [0, 0, 0] [0, 1, 2, 3] (fun s t h => by simp at h) p0 p7 x h
    · exact disj _ _ [0, 0, 1] [0, 1, 2, 3] (fun s t h => by simp at h) p1 p7 x h
    · exact disj _ _ [0, 1, 0] [0, 1, 2, 3] (fun s t h => by simp at h) p2 p7 x h
    · exact disj _ _ [0, 1, 1] [0, 1, 2, 3] (fun s t h => by simp at h) p3 p7 x h
    · exact disj _ _ [0, 1, 2, 0] [0, 1, 2, 3] (fun s t h => by simp at h) p4 p7 x h
    · exact disj _ _ [0, 1, 2, 1] [0, 1, 2, 3] (fun s t h => by simp at h) p5 p7 x h
    · exact disj _ _ [0, 1, 2, 2] [0, 1, 2, 3] (fun s t h => by simp at h) p6 p7 x h

private theorem clenB0 : connB0.length = 39 := by rw [length_eq_foldl]; decide
private theorem clenB1 : connB1.length = 110 := by rw [length_eq_foldl]; decide
private theorem clenB2 : connB2.length = 56 := by rw [length_eq_foldl]; decide
private theorem clenB3 : connB3.length = 110 := by rw [length_eq_foldl]; decide
private theorem clenB4 : connB4.length = 22 := by rw [length_eq_foldl]; decide
private theorem clenB5 : connB5.length = 60 := by rw [length_eq_foldl]; decide
private theorem clenB6 : connB6.length = 64 := by rw [length_eq_foldl]; decide
private theorem clenB7 : connB7.length = 87 := by rw [length_eq_foldl]; decide

private theorem mlenB0 : mapBranch0.length = 39 := by rw [length_eq_foldl]; decide
private theorem mlenB1 : mapBranch1.length = 110 := by rw [length_eq_foldl]; decide
private theorem mlenB2 : mapBranch2.length = 56 := by rw [length_eq_foldl]; decide
private theorem mlenB3 : mapBranch3.length = 110 := by rw [length_eq_foldl]; decide
private theorem mlenB4 : mapBranch4.length = 22 := by rw [length_eq_foldl]; decide
private theorem mlenB5 : mapBranch5.length = 60 := by rw [length_eq_foldl]; decide
private theorem mlenB6 : mapBranch6.length = 64 := by rw [length_eq_foldl]; decide
private theorem mlenB7 : mapBranch7.length = 87 := by rw [length_eq_foldl]; decide

theorem connRGS_eq_filter : connRGS = allRGS7.filter isConn26 := by
  unfold connRGS connB0 connB1 connB2 connB3 connB4 connB5 connB6 connB7 allRGS7
  simp only [List.filter_append]

theorem mem_connRGS_iff {r : List Nat} : r ∈ connRGS ↔ r ∈ allRGS7 ∧ isConn26 r = true := by
  rw [connRGS_eq_filter, List.mem_filter]

theorem connRGS_nodup : connRGS.Nodup := by
  rw [connRGS_eq_filter]
  exact allRGS7_nodup.filter isConn26

theorem connRGS_length : connRGS.length = 548 := by
  unfold connRGS
  simp only [List.length_append, clenB0, clenB1, clenB2, clenB3, clenB4, clenB5, clenB6, clenB7]

private def rowCountIn (l : List (List Nat)) (n : Nat) (sm : Bool) : Nat :=
  (l.filter (fun r => rgsNumBlocks r == n && rgsIsSmall r == sm)).length

private def branchRowTuple (l : List (List Nat)) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  l.foldl
    (fun (a, b, c, d, e, f) r =>
      let n := rgsNumBlocks r
      let sm := rgsIsSmall r
      (if n == 2 && sm then a + 1 else a,
       if n == 3 && sm then b + 1 else b,
       if n == 4 && sm then c + 1 else c,
       if n == 5 && sm then d + 1 else d,
       if n == 5 && !sm then e + 1 else e,
       if n == 6 && !sm then f + 1 else f))
    (0, 0, 0, 0, 0, 0)

private lemma branchRowTuple_eq (l : List (List Nat)) :
    branchRowTuple l =
      (rowCountIn l 2 true, rowCountIn l 3 true, rowCountIn l 4 true,
       rowCountIn l 5 true, rowCountIn l 5 false, rowCountIn l 6 false) := by
  have haux : ∀ (xs : List (List Nat)) (a b c d e f : Nat),
      xs.foldl
        (fun (a, b, c, d, e, f) r =>
          let n := rgsNumBlocks r
          let sm := rgsIsSmall r
          (if n == 2 && sm then a + 1 else a,
           if n == 3 && sm then b + 1 else b,
           if n == 4 && sm then c + 1 else c,
           if n == 5 && sm then d + 1 else d,
           if n == 5 && !sm then e + 1 else e,
           if n == 6 && !sm then f + 1 else f))
        (a, b, c, d, e, f) =
      (a + rowCountIn xs 2 true, b + rowCountIn xs 3 true, c + rowCountIn xs 4 true,
       d + rowCountIn xs 5 true, e + rowCountIn xs 5 false, f + rowCountIn xs 6 false) := by
    intro xs
    induction xs with
    | nil => intro a b c d e f; simp [rowCountIn]
    | cons r rs ih =>
      intro a b c d e f
      simp only [List.foldl_cons, ih]
      unfold rowCountIn
      simp only [List.filter_cons]
      have h1 : ∀ n (sm : Bool) k,
          (if rgsNumBlocks r == n && rgsIsSmall r == sm then k + 1 else k) +
            (rs.filter (fun x => rgsNumBlocks x == n && rgsIsSmall x == sm)).length =
          k + (if (rgsNumBlocks r == n && rgsIsSmall r == sm) = true
            then r :: rs.filter (fun x => rgsNumBlocks x == n && rgsIsSmall x == sm)
            else rs.filter (fun x => rgsNumBlocks x == n && rgsIsSmall x == sm)).length := by
        intro n sm k
        cases rgsNumBlocks r == n && rgsIsSmall r == sm
        · simp
        · simp; omega
      have hT : ∀ b : Bool, (b == true) = b := fun b => by cases b <;> rfl
      have hF : ∀ b : Bool, (b == false) = !b := fun b => by cases b <;> rfl
      simp only [hT, hF]
      refine Prod.ext (h1 2 true a) (Prod.ext (h1 3 true b) (Prod.ext (h1 4 true c)
        (Prod.ext (h1 5 true d) (Prod.ext (h1 5 false e) (h1 6 false f)))))
  unfold branchRowTuple
  simpa only [Nat.zero_add] using haux l 0 0 0 0 0 0

private theorem rt0 : branchRowTuple connB0 = (12, 18, 8, 0, 1, 0) := by decide
private theorem rt1 : branchRowTuple connB1 = (14, 46, 38, 7, 4, 1) := by decide
private theorem rt2 : branchRowTuple connB2 = (12, 27, 15, 0, 2, 0) := by decide
private theorem rt3 : branchRowTuple connB3 = (14, 46, 38, 7, 4, 1) := by decide
private theorem rt4 : branchRowTuple connB4 = (0, 10, 10, 0, 2, 0) := by decide
private theorem rt5 : branchRowTuple connB5 = (0, 21, 28, 7, 3, 1) := by decide
private theorem rt6 : branchRowTuple connB6 = (0, 23, 30, 7, 3, 1) := by decide
private theorem rt7 : branchRowTuple connB7 = (0, 0, 38, 27, 11, 11) := by decide

theorem row_part_counts :
    (connRGS.filter (fun r => rgsNumBlocks r == 2 && rgsIsSmall r == true)).length = 52 ∧
    (connRGS.filter (fun r => rgsNumBlocks r == 3 && rgsIsSmall r == true)).length = 191 ∧
    (connRGS.filter (fun r => rgsNumBlocks r == 4 && rgsIsSmall r == true)).length = 205 ∧
    (connRGS.filter (fun r => rgsNumBlocks r == 5 && rgsIsSmall r == true)).length = 55 ∧
    (connRGS.filter (fun r => rgsNumBlocks r == 5 && rgsIsSmall r == false)).length = 30 ∧
    (connRGS.filter (fun r => rgsNumBlocks r == 6 && rgsIsSmall r == false)).length = 15 := by
  have hsum : ∀ n sm,
      (connRGS.filter (fun r => rgsNumBlocks r == n && rgsIsSmall r == sm)).length =
      rowCountIn connB0 n sm + rowCountIn connB1 n sm + rowCountIn connB2 n sm +
      rowCountIn connB3 n sm + rowCountIn connB4 n sm + rowCountIn connB5 n sm +
      rowCountIn connB6 n sm + rowCountIn connB7 n sm := by
    intro n sm
    unfold connRGS rowCountIn
    simp only [List.filter_append, List.length_append]
  have e0 := (branchRowTuple_eq connB0).symm.trans rt0
  have e1 := (branchRowTuple_eq connB1).symm.trans rt1
  have e2 := (branchRowTuple_eq connB2).symm.trans rt2
  have e3 := (branchRowTuple_eq connB3).symm.trans rt3
  have e4 := (branchRowTuple_eq connB4).symm.trans rt4
  have e5 := (branchRowTuple_eq connB5).symm.trans rt5
  have e6 := (branchRowTuple_eq connB6).symm.trans rt6
  have e7 := (branchRowTuple_eq connB7).symm.trans rt7
  simp only [Prod.mk.injEq] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [hsum 2 true, hsum 3 true, hsum 4 true, hsum 5 true, hsum 5 false, hsum 6 false]
  omega

/-! ### Kernel verification of all 3,433 `(partition, cut)` witness mappings -/

private theorem checkB0 : checkBranchWits connB0 mapBranch0 = true := by decide
private theorem checkB1a : checkBranchSlice connB1 mapBranch1 0 55 = true := by decide
private theorem checkB1b : checkBranchSlice connB1 mapBranch1 55 110 = true := by decide
private theorem checkB2 : checkBranchWits connB2 mapBranch2 = true := by decide
private theorem checkB3a : checkBranchSlice connB3 mapBranch3 0 55 = true := by decide
private theorem checkB3b : checkBranchSlice connB3 mapBranch3 55 110 = true := by decide
private theorem checkB4 : checkBranchWits connB4 mapBranch4 = true := by decide
private theorem checkB5 : checkBranchWits connB5 mapBranch5 = true := by decide
private theorem checkB6 : checkBranchWits connB6 mapBranch6 = true := by decide
private theorem checkB7a : checkBranchSlice connB7 mapBranch7 0 44 = true := by decide
private theorem checkB7b : checkBranchSlice connB7 mapBranch7 44 87 = true := by decide

private lemma branch_zip_ok_of_two_slices {cb : List (List Nat)} {wb : List (List Nat)}
    {mid len : Nat} (hc : cb.length = len) (hw : wb.length = len)
    (h1 : checkBranchSlice cb wb 0 mid = true)
    (h2 : checkBranchSlice cb wb mid len = true) :
    cb.length = wb.length ∧
      ∀ e ∈ cb.zip wb,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true := by
  refine ⟨by omega, ?_⟩
  intro e he
  rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
  have hzip_len : (cb.zip wb).length = len := by rw [List.length_zip, hc, hw, Nat.min_self]
  have hmem_slice : ∀ lo hi' (_ : lo ≤ i) (_ : i < hi')
      (_ : checkBranchSlice cb wb lo hi' = true),
      checkPartWits mkProbTries (trieOfListAux 6 domainPatterns)
        (cb.zip wb)[i].1 (cb.zip wb)[i].2 = true := by
    intro lo hi' hlo hhi hchk
    unfold checkBranchSlice at hchk
    have hall := List.all_eq_true.mp hchk
    have hidx : i - lo < (((cb.zip wb).drop lo).take (hi' - lo)).length := by
      simp only [List.length_take, List.length_drop, hzip_len]; omega
    have hadd : lo + (i - lo) = i := by omega
    have hget : (((cb.zip wb).drop lo).take (hi' - lo))[i - lo] = (cb.zip wb)[i] := by
      simp only [List.getElem_take, List.getElem_drop, hadd]
    have hres := hall _ (List.getElem_mem hidx)
    rwa [hget] at hres
  by_cases hlt : i < mid
  · exact hmem_slice 0 mid (by omega) hlt h1
  · exact hmem_slice mid len (by omega) (by omega) h2

private lemma branch_zip_ok_of_wits {cb : List (List Nat)} {wb : List (List Nat)}
    (hchk : checkBranchWits cb wb = true) :
    cb.length = wb.length ∧
      ∀ e ∈ cb.zip wb,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true := by
  unfold checkBranchWits at hchk
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  exact hchk

/-- All 8 branches of connected RGS partitions match their witness lists in `MapData`. -/
theorem connBranches_zip_ok :
    (connB0.length = mapBranch0.length ∧
      ∀ e ∈ connB0.zip mapBranch0,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) ∧
    (connB1.length = mapBranch1.length ∧
      ∀ e ∈ connB1.zip mapBranch1,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) ∧
    (connB2.length = mapBranch2.length ∧
      ∀ e ∈ connB2.zip mapBranch2,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) ∧
    (connB3.length = mapBranch3.length ∧
      ∀ e ∈ connB3.zip mapBranch3,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) ∧
    (connB4.length = mapBranch4.length ∧
      ∀ e ∈ connB4.zip mapBranch4,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) ∧
    (connB5.length = mapBranch5.length ∧
      ∀ e ∈ connB5.zip mapBranch5,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) ∧
    (connB6.length = mapBranch6.length ∧
      ∀ e ∈ connB6.zip mapBranch6,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) ∧
    (connB7.length = mapBranch7.length ∧
      ∀ e ∈ connB7.zip mapBranch7,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) :=
  ⟨branch_zip_ok_of_wits checkB0,
   branch_zip_ok_of_two_slices clenB1 mlenB1 checkB1a checkB1b,
   branch_zip_ok_of_wits checkB2,
   branch_zip_ok_of_two_slices clenB3 mlenB3 checkB3a checkB3b,
   branch_zip_ok_of_wits checkB4,
   branch_zip_ok_of_wits checkB5,
   branch_zip_ok_of_wits checkB6,
   branch_zip_ok_of_two_slices clenB7 mlenB7 checkB7a checkB7b⟩

private lemma branch_exists_ws {cb : List (List Nat)} {wb : List (List Nat)}
    (hok : cb.length = wb.length ∧
      ∀ e ∈ cb.zip wb,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) e.1 e.2 = true) :
    ∀ r ∈ cb, ∃ ws : List Nat,
      checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) r ws = true := by
  intro r hr
  rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
  refine ⟨wb[i]'(by omega), ?_⟩
  have hidx : i < (cb.zip wb).length := by rw [List.length_zip]; omega
  have hres := hok.2 _ (List.getElem_mem hidx)
  simpa only [List.getElem_zip] using hres

/-- Every connected 2..6-block RGS `r ∈ connRGS` and every cut `c ∈ rgsCuts r` has a
kernel-verified mapping witness in `ProbTries` and `domainPatterns`. -/
theorem connRGS_cut_mapped :
    ∀ r ∈ connRGS, ∀ c ∈ rgsCuts r,
      ∃ wit : Nat, checkMapEntry mkProbTries (trieOfListAux 6 domainPatterns) r c wit = true := by
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := connBranches_zip_ok
  have hall : ∀ r ∈ connRGS,
      ∃ ws : List Nat,
        checkPartWits mkProbTries (trieOfListAux 6 domainPatterns) r ws = true := by
    intro r hr
    unfold connRGS at hr
    simp only [List.mem_append, or_assoc] at hr
    rcases hr with h | h | h | h | h | h | h | h
    · exact branch_exists_ws b0 r h
    · exact branch_exists_ws b1 r h
    · exact branch_exists_ws b2 r h
    · exact branch_exists_ws b3 r h
    · exact branch_exists_ws b4 r h
    · exact branch_exists_ws b5 r h
    · exact branch_exists_ws b6 r h
    · exact branch_exists_ws b7 r h
  intro r hr c hc
  rcases hall r hr with ⟨ws, hws⟩
  unfold checkPartWits at hws
  rw [Bool.and_eq_true, beq_iff_eq] at hws
  rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
  refine ⟨ws[i]'(by omega), ?_⟩
  have hidx : i < ((rgsCuts r).zip ws).length := by rw [List.length_zip]; omega
  have hres := List.all_eq_true.mp hws.2 _ (List.getElem_mem hidx)
  simpa only [List.getElem_zip, checkMapEntry] using hres

end CubicCensus
