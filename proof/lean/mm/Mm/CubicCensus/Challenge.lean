import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation

/-!
Challenge statements for the finite rank census and graph geometry in
`writeup/cubic-parity.md` §§1–3 (matching `verify/cubic-parity/count.py`).

Scope note: this file states ONLY the finite combinatorial, structural, and
rank-profile results of §§1 and 3:
1. `GeometrySection1`: structural properties of the pentagonal bipyramid `T`,
   its dual multigraph `T'`, and the 16-vertex bipartite seed graph `H`.
2. `CubicCensusBound`: for every valid face-partition rank profile `(φ, b, K)`
   with `2 ≤ n ≤ 6` blocks, either the profile is principal, or there exists an
   insertion ordering `π : Equiv.Perm (Fin n)` with `2 * orderCost K π < interpartWeight φ K`,
   or the profile is one of the four exceptional octahedral profiles.
3. `ExceptionalSharpness`: all four exceptional octahedral profiles are valid,
   nonprincipal, and attain exact equality `min_π (2 * orderCost K π) = 38 = w`
   in the elementary insertion recurrence.
4. `CensusTableCounts`: exact cardinalities matching every entry of the §3 table
   (877 set partitions of `Fin 7`; 52, 191, 205, 55, 30, 15 connected partitions;
   7, 21, 35, 0, 0, 0 principal; 149, 2616, 24065, 78875, 345, 670 nonprincipal;
   and 0, 0, 0, 0, 0, 4 exceptions).

It does NOT formalize the finite-field Fourier inversion, the algebraic insertion
bounds, the §3 hand bound (`≤ 18`) for the octahedron and 7-block unsigned graph,
the §4–§5 parity/score construction, §6 norm bounds, or §7 regular completion.
-/

namespace CubicCensus

/-- The ten triangular faces of the pentagonal bipyramid `T` (§1, order 0..9). -/
def triangles (i : Fin 10) : Finset (Fin 7) :=
  match i.val with
  | 0 => {2, 3, 6}
  | 1 => {1, 2, 3}
  | 2 => {0, 1, 4}
  | 3 => {1, 2, 4}
  | 4 => {2, 4, 6}
  | 5 => {0, 1, 5}
  | 6 => {1, 3, 5}
  | 7 => {3, 5, 6}
  | 8 => {0, 5, 6}
  | _ => {0, 4, 6}

/-- Two distinct faces are adjacent in `T` iff they form the intersection of two
distinct triangles of `T`. -/
def adjT (u v : Fin 7) : Prop :=
  u ≠ v ∧ ∃ i j : Fin 10, i ≠ j ∧ triangles i ∩ triangles j = {u, v}

/-- The six doubled edges of `T'` in order (corresponding to subdivision vertices `10..15`). -/
def doubledEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 4), (2, 3), (2, 4), (3, 5), (5, 6)]

/-- Whether unordered pair `{u, v}` is one of the six doubled edges of `T'`. -/
def isDoubled (u v : Fin 7) : Prop :=
  (u, v) ∈ doubledEdges ∨ (v, u) ∈ doubledEdges

/-- Edge multiplicity of `{u, v}` in the dual multigraph `T'` (`M` in `count.py`). -/
noncomputable def multT' (u v : Fin 7) : Nat :=
  open Classical in
  if adjT u v then (if isDoubled u v then 2 else 1) else 0

/-- Induced connectivity of a set of faces `S` in the simple graph `T`. -/
def ConnectedInT (S : Finset (Fin 7)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S,
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adjT x y) u v

/-- Fiber (block) of a face-partition map `φ : Fin 7 → Fin n`. -/
def fiber {n : Nat} (φ : Fin 7 → Fin n) (i : Fin n) : Finset (Fin 7) :=
  Finset.univ.filter (fun u => φ u = i)

/-- A surjective map `φ : Fin 7 → Fin n` whose fibers are connected in `T`. -/
def IsConnectedPartition {n : Nat} (φ : Fin 7 → Fin n) : Prop :=
  Function.Surjective φ ∧ ∀ i : Fin n, ConnectedInT (fiber φ i)

/-- Smallness condition of §2: at most four blocks, or five blocks with two of size two
(equivalently, all five blocks have size at most two). -/
def IsSmall {n : Nat} (φ : Fin 7 → Fin n) : Prop :=
  n ≤ 4 ∨ (n = 5 ∧ ∀ i : Fin n, (fiber φ i).card ≤ 2)

/-- Total edge multiplicity in `T'` between distinct blocks `i` and `j`. -/
noncomputable def blockWeight {n : Nat} (φ : Fin 7 → Fin n) (i j : Fin n) : Nat :=
  if i = j then 0
  else ∑ u : Fin 7, ∑ v : Fin 7, if φ u = i ∧ φ v = j then multT' u v else 0

/-- Interpart rank weight `w = ∑_{i < j} W(i, j) * K(i, j)` of §3. -/
noncomputable def interpartWeight {n : Nat} (φ : Fin 7 → Fin n)
    (K : Fin n → Fin n → Fin 4) : Nat :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val < j.val then blockWeight φ i j * (K i j).val else 0

/-- A valid §3 rank profile `(φ, b, K)` on `2 ≤ n ≤ 6` connected blocks. -/
def ValidProfile {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    (K : Fin n → Fin n → Fin 4) : Prop :=
  2 ≤ n ∧ n ≤ 6 ∧
  IsConnectedPartition φ ∧
  (¬ IsSmall φ → ∀ i : Fin n, b i = false) ∧
  (∃ a : Fin n, 2 ≤ (fiber φ a).card ∧ b a = false) ∧
  (∀ i : Fin n, K i i = 0) ∧
  (∀ i j : Fin n, K i j = K j i) ∧
  (∀ i j : Fin n, 0 < blockWeight φ i j →
    if b i = b j then (K i j).val = 2 else (K i j).val = 1 ∨ (K i j).val = 3) ∧
  (∀ i j k : Fin n, (K i k).val ≤ (K i j).val + (K j k).val)

/-- Principal rank profile of §3: cut bits vanish on nonsingleton blocks, and
`K(i, j) = b(i) + b(j)` for all distinct blocks `i ≠ j`. -/
def IsPrincipal {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    (K : Fin n → Fin n → Fin 4) : Prop :=
  (∀ i : Fin n, b i = true → (fiber φ i).card = 1) ∧
  (∀ i j : Fin n, i ≠ j →
    (K i j).val = (if b i then 1 else 0) + (if b j then 1 else 0))

/-- Coalesce duplicate parents (`K u v = 0`) preserving first occurrence. -/
def dedupParentsAux {n : Nat} (K : Fin n → Fin n → Fin 4)
    (seen : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => seen.reverse
  | u :: rest =>
    if seen.any (fun v => (K u v).val == 0) then dedupParentsAux K seen rest
    else dedupParentsAux K (u :: seen) rest

/-- Deduplicate a list of previously inserted parents up to distance zero. -/
def dedupParents {n : Nat} (K : Fin n → Fin n → Fin 4) (B : List (Fin n)) : List (Fin n) :=
  dedupParentsAux K [] B

/-- Elementary insertion cost `c(x, B)` of §3 (`cost(K, x, B)` in `count.py`). -/
def stepCost {n : Nat} (K : Fin n → Fin n → Fin 4) (x : Fin n) (B : List (Fin n)) : Nat :=
  let B' := dedupParents K B
  if B'.any (fun u => (K x u).val == 0) then 0
  else
    let tight := B'.filter (fun u => (K x u).val == 1)
    let mid := B'.filter (fun u => (K x u).val == 2)
    if 2 ≤ tight.length then 1
    else match tight with
    | y :: _ =>
      let rel := mid.filter (fun u => 2 ≤ (K y u).val)
      if rel.any (fun u => rel.any (fun v =>
           u != v && ((K y u).val == 3 || (K y v).val == 3 || (K u v).val == 3))) then 1
      else if !rel.isEmpty then 2
      else 3
    | [] =>
      if 3 ≤ mid.length && mid.any (fun u => mid.any (fun v => 2 ≤ (K u v).val)) then 3
      else 6 - min 2 mid.length

/-- Total elementary insertion cost along an ordering `π : Equiv.Perm (Fin n)`
(anchoring `π 0` at cost `0`, then inserting `π t` with parents `π 0, ..., π (t - 1)`). -/
def orderCost {n : Nat} (K : Fin n → Fin n → Fin 4) (π : Equiv.Perm (Fin n)) : Nat :=
  ∑ t : Fin n,
    if t.val = 0 then 0
    else stepCost K (π t) (((List.finRange n).filter (fun s => s.val < t.val)).map π)

/-- The four contracted face pairs giving the exceptional octahedral profiles of §3. -/
def exceptionalContractedPairs : List (Finset (Fin 7)) :=
  [{0, 4}, {2, 3}, {2, 4}, {3, 5}]

/-- Exceptional octahedral profile of §3: six blocks, zero bits, unique nonsingleton
block in `{{0,4}, {2,3}, {2,4}, {3,5}}`, interpart weight 38, and `K_{2,2,2}` distance
pattern (rank 2 on edges, rank 3 on the three opposite non-edges). -/
def IsExceptionalOctahedron {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    (K : Fin n → Fin n → Fin 4) : Prop :=
  n = 6 ∧
  (∀ i : Fin n, b i = false) ∧
  (∃ a : Fin n, fiber φ a ∈ exceptionalContractedPairs ∧
    ∀ j : Fin n, j ≠ a → (fiber φ j).card = 1) ∧
  interpartWeight φ K = 38 ∧
  (∀ i j : Fin n, i ≠ j → (0 < blockWeight φ i j ↔ (K i j).val = 2)) ∧
  (∀ i : Fin n,
    (Finset.univ.filter (fun j => (K i j).val = 2)).card = 4 ∧
    (Finset.univ.filter (fun j => (K i j).val = 3)).card = 1)

/-- Step type (pair of incident faces) of a potential edge `{x, y}` of the 16-vertex
seed graph `H` from §1. -/
def seedStepType (x y : Fin 16) : Option (Finset (Fin 7)) :=
  if x = y then none
  else if hx : x.val < 10 then
    if hy : y.val < 10 then
      let S := triangles ⟨x.val, hx⟩ ∩ triangles ⟨y.val, hy⟩
      if S.card = 2 ∧ ¬ (∃ p ∈ doubledEdges, ({p.1, p.2} : Finset (Fin 7)) = S) then
        some S
      else none
    else
      match doubledEdges[y.val - 10]? with
      | some (u, v) =>
        if ({u, v} : Finset (Fin 7)) ⊆ triangles ⟨x.val, hx⟩ then some {u, v} else none
      | none => none
  else if hy : y.val < 10 then
    match doubledEdges[x.val - 10]? with
    | some (u, v) =>
      if ({u, v} : Finset (Fin 7)) ⊆ triangles ⟨y.val, hy⟩ then some {u, v} else none
    | none => none
  else none

/-- Adjacency in the 16-vertex seed graph `H`. -/
def adjH (x y : Fin 16) : Prop :=
  (seedStepType x y).isSome

/-- Left bipartition side of `H` from §1. -/
def leftH : Finset (Fin 16) :=
  {0, 1, 2, 5, 9, 13, 14, 15}

/-- Face permutation `(0 5)(1 6)(3 4)` induced by the nontrivial automorphism of `H`. -/
def flipFace (u : Fin 7) : Fin 7 :=
  match u.val with
  | 0 => 5
  | 1 => 6
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 0
  | _ => 1

/-- Nontrivial bipartition-swapping automorphism `τ` of `H` from §5. -/
def tauH (x : Fin 16) : Fin 16 :=
  match x.val with
  | 0 => 3
  | 1 => 4
  | 2 => 7
  | 3 => 0
  | 4 => 1
  | 5 => 8
  | 6 => 9
  | 7 => 2
  | 8 => 5
  | 9 => 6
  | 10 => 15
  | 11 => 14
  | 12 => 13
  | 13 => 12
  | 14 => 11
  | _ => 10

/-- A set partition of `Fin 7`: pairwise disjoint nonempty blocks covering `Fin 7`. -/
def IsSetPartition (P : Finset (Finset (Fin 7))) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
  P.biUnion id = Finset.univ

/-- Canonical numbering of a connected `n`-block partition of `Fin 7`: blocks are ordered
by decreasing cardinality, breaking ties by smallest element (matching `count.py`). -/
def IsCanonicalMap {n : Nat} (φ : Fin 7 → Fin n) : Prop :=
  IsConnectedPartition φ ∧
  ∀ i j : Fin n, i.val < j.val →
    (fiber φ j).card < (fiber φ i).card ∨
    ((fiber φ j).card = (fiber φ i).card ∧
      ∃ u ∈ fiber φ i, ∀ v ∈ fiber φ j, u.val < v.val)

/-- Canonical valid profile for exact §3 table counting: canonical partition map with
anchor bit `b 0 = false` (block `0` is a largest block). -/
def CanonValidProfile {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    (K : Fin n → Fin n → Fin 4) : Prop :=
  IsCanonicalMap φ ∧ ValidProfile φ b K ∧ ∀ h0 : 0 < n, b ⟨0, h0⟩ = false

/-- Challenge 1: Structural geometry of `T`, `T'`, and `H` from §1 (`count.py: geometry()`). -/
def GeometrySection1 : Prop :=
  open Classical in
  -- 15 simple edges in T and 21 multigraph edges in T'
  (∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val ∧ adjT u v then 1 else 0) = 15 ∧
  (∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val then multT' u v else 0) = 21 ∧
  -- Every face has perimeter 6 in T' and degree ≥ 4 in T
  (∀ v : Fin 7, (∑ u : Fin 7, multT' v u) = 6) ∧
  (∀ v : Fin 7, 4 ≤ (Finset.univ.filter (fun u => adjT v u)).card) ∧
  -- Minimum cut with both sides ≥ 2 has size 8
  (∀ A : Finset (Fin 7), 2 ≤ A.card → A.card ≤ 5 →
    8 ≤ ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, multT' u v) ∧
  (∃ A : Finset (Fin 7), A.card = 2 ∧
    (∑ u ∈ A, ∑ v ∈ Finset.univ \ A, multT' u v) = 8) ∧
  -- Independence number of T is 2
  (∀ A : Finset (Fin 7), A.card = 3 → ∃ u ∈ A, ∃ v ∈ A, adjT u v) ∧
  (¬ adjT 1 6) ∧
  -- Deleting at most 3 vertices leaves T connected
  (∀ A : Finset (Fin 7), A.card = 4 → ConnectedInT A) ∧
  -- Three faces induce at most 5 edges of T'
  (∀ A : Finset (Fin 7), A.card = 3 →
    (∑ u ∈ A, ∑ v ∈ A, if u.val < v.val then multT' u v else 0) ≤ 5) ∧
  -- 63 masks of size 1..3, each edge of T contained in 6 masks
  (Finset.univ.filter (fun S : Finset (Fin 7) => 1 ≤ S.card ∧ S.card ≤ 3)).card = 63 ∧
  (∀ u v : Fin 7, adjT u v →
    (Finset.univ.filter (fun S : Finset (Fin 7) =>
      1 ≤ S.card ∧ S.card ≤ 3 ∧ u ∈ S ∧ v ∈ S)).card = 6) ∧
  -- Seed graph H: 21 edges, connected, bipartite, degrees [3]*10 + [2]*6,
  -- 7 facial 6-cycles, and automorphism tauH inducing flipFace and fixing {5, 8}
  (∑ x : Fin 16, ∑ y : Fin 16, if x.val < y.val ∧ adjH x y then 1 else 0) = 21 ∧
  (∀ x y : Fin 16, Relation.ReflTransGen adjH x y) ∧
  (∀ x y : Fin 16, adjH x y → (x ∈ leftH) ≠ (y ∈ leftH)) ∧
  (∀ x : Fin 16,
    (Finset.univ.filter (fun y => adjH x y)).card = if x.val < 10 then 3 else 2) ∧
  (∀ a : Fin 7,
    let adjFace : Fin 16 → Fin 16 → Prop :=
      fun x y => ∃ S, seedStepType x y = some S ∧ a ∈ S
    let verts := Finset.univ.filter (fun x : Fin 16 => ∃ y, adjFace x y)
    (∑ x : Fin 16, ∑ y : Fin 16, if x.val < y.val ∧ adjFace x y then 1 else 0) = 6 ∧
    verts.card = 6 ∧
    (∀ x ∈ verts, (Finset.univ.filter (fun y => adjFace x y)).card = 2) ∧
    (∀ x ∈ verts, ∀ y ∈ verts, Relation.ReflTransGen adjFace x y)) ∧
  (∀ x : Fin 16, tauH (tauH x) = x) ∧
  (∀ x : Fin 16, (tauH x ∈ leftH) ≠ (x ∈ leftH)) ∧
  (∀ x y : Fin 16, seedStepType (tauH x) (tauH y) =
    (seedStepType x y).map (fun S => S.image flipFace)) ∧
  seedStepType 5 8 = some {0, 5} ∧ tauH 5 = 8

/-- Challenge 2: Universal §3 finite rank-census theorem. Every valid profile on
`2 ≤ n ≤ 6` connected blocks is either principal, strictly beats `w / 2` along some
insertion ordering `π`, or is one of the four exceptional octahedral profiles. -/
def CubicCensusBound : Prop :=
  ∀ (n : Nat) (φ : Fin 7 → Fin n) (b : Fin n → Bool) (K : Fin n → Fin n → Fin 4),
    ValidProfile φ b K →
    IsPrincipal φ b K ∨
    (∃ π : Equiv.Perm (Fin n), 2 * orderCost K π < interpartWeight φ K) ∨
    IsExceptionalOctahedron φ b K

/-- Challenge 3: Sharpness and realization of the four exceptional octahedral profiles.
Every exceptional profile is stuck at `2 * orderCost K π ≥ 38 = w` for all orderings
(with equality attained), and all four contracted pairs realize such a valid profile. -/
def ExceptionalSharpness : Prop :=
  (∀ (n : Nat) (φ : Fin 7 → Fin n) (b : Fin n → Bool) (K : Fin n → Fin n → Fin 4),
    ValidProfile φ b K → IsExceptionalOctahedron φ b K →
    ¬ IsPrincipal φ b K ∧
    (∀ π : Equiv.Perm (Fin n), 38 ≤ 2 * orderCost K π) ∧
    (∃ π : Equiv.Perm (Fin n), 2 * orderCost K π = 38)) ∧
  (∀ e ∈ exceptionalContractedPairs,
    ∃ (φ : Fin 7 → Fin 6) (b : Fin 6 → Bool) (K : Fin 6 → Fin 6 → Fin 4),
      ValidProfile φ b K ∧ IsExceptionalOctahedron φ b K ∧ ∃ a : Fin 6, fiber φ a = e)

/-- Exact counts for one row `(n, smallMode)` of the §3 census table. -/
def RowCounts (n : Nat) (smallMode : Bool)
    (expParts expPrinc expOther expExcep : Nat) : Prop :=
  open Classical in
  Fintype.card {φ : Fin 7 → Fin n // IsCanonicalMap φ ∧ (IsSmall φ ↔ smallMode = true)} =
    expParts ∧
  Fintype.card {t : (Fin 7 → Fin n) × (Fin n → Bool) × (Fin n → Fin n → Fin 4) //
    (IsSmall t.1 ↔ smallMode = true) ∧
    CanonValidProfile t.1 t.2.1 t.2.2 ∧
    IsPrincipal t.1 t.2.1 t.2.2} = expPrinc ∧
  Fintype.card {t : (Fin 7 → Fin n) × (Fin n → Bool) × (Fin n → Fin n → Fin 4) //
    (IsSmall t.1 ↔ smallMode = true) ∧
    CanonValidProfile t.1 t.2.1 t.2.2 ∧
    ¬ IsPrincipal t.1 t.2.1 t.2.2} = expOther ∧
  Fintype.card {t : (Fin 7 → Fin n) × (Fin n → Bool) × (Fin n → Fin n → Fin 4) //
    (IsSmall t.1 ↔ smallMode = true) ∧
    CanonValidProfile t.1 t.2.1 t.2.2 ∧
    ¬ IsPrincipal t.1 t.2.1 t.2.2 ∧
    ∀ π : Equiv.Perm (Fin n), interpartWeight t.1 t.2.2 ≤ 2 * orderCost t.2.2 π} = expExcep

/-- Challenge 4: Exact census counts for Bell(7) = 877 set partitions and all six rows
of the table in `writeup/cubic-parity.md` §3 (`count.py`). -/
def CensusTableCounts : Prop :=
  (∃ S : Finset (Finset (Finset (Fin 7))), (∀ P, P ∈ S ↔ IsSetPartition P) ∧ S.card = 877) ∧
  RowCounts 2 true 52 7 149 0 ∧
  RowCounts 3 true 191 21 2616 0 ∧
  RowCounts 4 true 205 35 24065 0 ∧
  RowCounts 5 true 55 0 78875 0 ∧
  RowCounts 5 false 30 0 345 0 ∧
  RowCounts 6 false 15 0 670 4

end CubicCensus
