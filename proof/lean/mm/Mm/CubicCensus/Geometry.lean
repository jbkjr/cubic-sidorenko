import Mm.CubicCensus.Challenge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
Computational helpers and proof of `GeometrySection1` (structural properties of
the pentagonal bipyramid `T`, its dual multigraph `T'`, and the 16-vertex
bipartite seed graph `H`).
-/

namespace CubicCensus

/-- Adjacency bitmask in `T` for each face `0..6` (equator `0-4-2-3-5-0`, poles `1, 6`). -/
def adjTMask (u : Nat) : Nat :=
  match u with
  | 0 => 0b1110010 -- {1, 4, 5, 6}
  | 1 => 0b0111101 -- {0, 2, 3, 4, 5}
  | 2 => 0b1011010 -- {1, 3, 4, 6}
  | 3 => 0b1100110 -- {1, 2, 5, 6}
  | 4 => 0b1000111 -- {0, 1, 2, 6}
  | 5 => 0b1001011 -- {0, 1, 3, 6}
  | _ => 0b0111101 -- {0, 2, 3, 4, 5}

/-- Fast boolean adjacency in `T`. -/
def adjTBool (u v : Fin 7) : Bool :=
  (adjTMask u.val).testBit v.val

/-- Fast boolean predicate for doubled edges of `T'`. -/
def isDoubledBool (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 4) || (a == 2 && b == 3) ||
  (a == 2 && b == 4) || (a == 3 && b == 5) || (a == 5 && b == 6)

/-- Fast computable multiplicity in `T'`. -/
def multT'Nat (u v : Fin 7) : Nat :=
  if adjTBool u v then (if isDoubledBool u v then 2 else 1) else 0

/-- Direct triangle membership test matching `triangles`. -/
private def inTriBool (i : Fin 10) (u : Fin 7) : Bool :=
  match i.val with
  | 0 => u.val == 2 || u.val == 3 || u.val == 6
  | 1 => u.val == 1 || u.val == 2 || u.val == 3
  | 2 => u.val == 0 || u.val == 1 || u.val == 4
  | 3 => u.val == 1 || u.val == 2 || u.val == 4
  | 4 => u.val == 2 || u.val == 4 || u.val == 6
  | 5 => u.val == 0 || u.val == 1 || u.val == 5
  | 6 => u.val == 1 || u.val == 3 || u.val == 5
  | 7 => u.val == 3 || u.val == 5 || u.val == 6
  | 8 => u.val == 0 || u.val == 5 || u.val == 6
  | _ => u.val == 0 || u.val == 4 || u.val == 6

private lemma mem_triangles_iff (i : Fin 10) (u : Fin 7) :
    u ∈ triangles i ↔ inTriBool i u = true := by
  fin_cases i <;> fin_cases u <;> decide

private lemma tri_inter_eq_pair (i j : Fin 10) (u v : Fin 7) :
    triangles i ∩ triangles j = {u, v} ↔
      ∀ w : Fin 7, (inTriBool i w && inTriBool j w) = (w == u || w == v) := by
  constructor
  · intro h w
    have hw := Finset.ext_iff.mp h w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_triangles_iff] at hw
    cases hb : (inTriBool i w && inTriBool j w) <;> cases hr : (w == u || w == v)
    · rfl
    · simp only [Bool.or_eq_true, beq_iff_eq] at hr
      have h1 : inTriBool i w = true ∧ inTriBool j w = true := hw.mpr hr
      simp [h1.1, h1.2] at hb
    · simp only [Bool.and_eq_true] at hb
      have h1 : w = u ∨ w = v := hw.mp hb
      rcases h1 with rfl | rfl <;> simp at hr
    · rfl
  · intro h
    ext w
    have hw := h w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_triangles_iff]
    constructor
    · intro ⟨hi, hj⟩
      have h1 : (inTriBool i w && inTriBool j w) = true := by simp [hi, hj]
      rw [hw] at h1
      simpa [Bool.or_eq_true, beq_iff_eq] using h1
    · intro h2
      have h1 : (w == u || w == v) = true := by simpa [Bool.or_eq_true, beq_iff_eq] using h2
      rw [← hw] at h1
      simpa [Bool.and_eq_true] using h1

private def adjTFromTri (u v : Fin 7) : Bool :=
  u != v &&
  (List.finRange 10).any (fun i =>
    (List.finRange 10).any (fun j =>
      i != j &&
      (List.finRange 7).all (fun w =>
        (inTriBool i w && inTriBool j w) == (w == u || w == v))))

private lemma adjTFromTri_eq_adjTBool : ∀ u v : Fin 7, adjTFromTri u v = adjTBool u v := by
  decide

theorem adjT_iff_adjTBool (u v : Fin 7) : adjT u v ↔ adjTBool u v = true := by
  rw [← adjTFromTri_eq_adjTBool u v]
  unfold adjT adjTFromTri
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange, true_and,
    List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hne, i, j, hij, heq⟩
    exact ⟨hne, i, j, hij, fun w _ => (tri_inter_eq_pair i j u v).mp heq w⟩
  · rintro ⟨hne, i, j, hij, hall⟩
    exact ⟨hne, i, j, hij, (tri_inter_eq_pair i j u v).mpr (fun w => hall w trivial)⟩

theorem isDoubled_iff_bool (u v : Fin 7) : isDoubled u v ↔ isDoubledBool u v = true := by
  unfold isDoubled
  fin_cases u <;> fin_cases v <;> decide

theorem multT'_eq_multT'Nat (u v : Fin 7) : multT' u v = multT'Nat u v := by
  unfold multT' multT'Nat
  by_cases ha : adjT u v
  · have hab : adjTBool u v = true := (adjT_iff_adjTBool u v).mp ha
    by_cases hd : isDoubled u v
    · have hdb : isDoubledBool u v = true := (isDoubled_iff_bool u v).mp hd
      simp [ha, hab, hd, hdb]
    · have hdb : isDoubledBool u v = false := by
        cases h : isDoubledBool u v
        · rfl
        · exact absurd ((isDoubled_iff_bool u v).mpr h) hd
      simp [ha, hab, hd, hdb]
  · have hab : adjTBool u v = false := by
      cases h : adjTBool u v
      · rfl
      · exact absurd ((adjT_iff_adjTBool u v).mpr h) ha
    simp [ha, hab]

theorem adjT_symm {u v : Fin 7} (h : adjT u v) : adjT v u := by
  rw [adjT_iff_adjTBool] at h ⊢
  have hsym : ∀ a b : Fin 7, adjTBool a b = adjTBool b a := by decide
  rw [hsym]
  exact h

theorem adjT_irrefl (u : Fin 7) : ¬ adjT u u := by
  rw [adjT_iff_adjTBool]
  have hirr : ∀ a : Fin 7, adjTBool a a = false := by decide
  simp [hirr]

theorem multT'_symm (u v : Fin 7) : multT' u v = multT' v u := by
  rw [multT'_eq_multT'Nat, multT'_eq_multT'Nat]
  have hsym : ∀ a b : Fin 7, multT'Nat a b = multT'Nat b a := by decide
  exact hsym u v

theorem multT'_diag (u : Fin 7) : multT' u u = 0 := by
  rw [multT'_eq_multT'Nat]
  have h0 : ∀ a : Fin 7, multT'Nat a a = 0 := by decide
  exact h0 u

theorem multT'_pos_iff_adjT (u v : Fin 7) : 0 < multT' u v ↔ adjT u v := by
  rw [multT'_eq_multT'Nat, adjT_iff_adjTBool]
  have h : ∀ a b : Fin 7, 0 < multT'Nat a b ↔ adjTBool a b = true := by decide
  exact h u v

theorem flipFace_invol (u : Fin 7) : flipFace (flipFace u) = u := by
  fin_cases u <;> decide

theorem flipFace_adjT (u v : Fin 7) : adjT (flipFace u) (flipFace v) ↔ adjT u v := by
  rw [adjT_iff_adjTBool, adjT_iff_adjTBool]
  have h : ∀ a b : Fin 7, adjTBool (flipFace a) (flipFace b) = adjTBool a b := by decide
  rw [h]

theorem flipFace_multT' (u v : Fin 7) : multT' (flipFace u) (flipFace v) = multT' u v := by
  rw [multT'_eq_multT'Nat, multT'_eq_multT'Nat]
  have h : ∀ a b : Fin 7, multT'Nat (flipFace a) (flipFace b) = multT'Nat a b := by decide
  exact h u v

/-! ### Bitmask representation of subsets of `Fin 7` and induced connectivity -/

/-- Helper lemma: `(1 <<< k).testBit m = true ↔ m = k`. -/
private lemma testBit_one_shiftLeft (k m : Nat) :
    (1 <<< k).testBit m = true ↔ m = k := by
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hge, h1⟩
    cases hd : m - k with
    | zero => omega
    | succ d =>
      rw [hd, Nat.testBit_succ] at h1
      simp at h1
  · rintro rfl
    exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩

/-- 7-bit mask of a subset `S ⊆ Fin 7` built by bitwise OR. -/
def maskOfFinset (S : Finset (Fin 7)) : Nat :=
  (List.finRange 7).foldl (fun acc u => if u ∈ S then acc ||| (1 <<< u.val) else acc) 0

/-- Subset of `Fin 7` from a 7-bit mask `m`. -/
def finsetOfMask (m : Nat) : Finset (Fin 7) :=
  Finset.univ.filter (fun u : Fin 7 => m.testBit u.val = true)

private lemma maskOfFinset_foldl_lt (S : Finset (Fin 7)) (l : List (Fin 7)) (acc : Nat)
    (hacc : acc < 128) :
    (l.foldl (fun a u => if u ∈ S then a ||| (1 <<< u.val) else a) acc) < 128 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons u us ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      have hsh : (1 <<< u.val) < 2 ^ 7 := by fin_cases u <;> decide
      exact Nat.or_lt_two_pow hacc hsh
    · simp [hu, hacc]

theorem maskOfFinset_lt (S : Finset (Fin 7)) : maskOfFinset S < 128 :=
  maskOfFinset_foldl_lt S (List.finRange 7) 0 (by decide)

private lemma testBit_maskOfFinset_aux (S : Finset (Fin 7)) (l : List (Fin 7)) (acc : Nat)
    (u : Fin 7) :
    (l.foldl (fun a x => if x ∈ S then a ||| (1 <<< x.val) else a) acc).testBit u.val = true ↔
      acc.testBit u.val = true ∨ (u ∈ l ∧ u ∈ S) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
      constructor
      · rintro ((ha | hval) | ⟨hm, hs⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inl (Fin.ext hval), (Fin.ext hval) ▸ hx⟩
        · exact Or.inr ⟨Or.inr hm, hs⟩
      · rintro (ha | ⟨rfl | hm, hs⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hm, hs⟩
    · simp only [hx, ↓reduceIte]
      constructor
      · rintro (ha | ⟨hm, hs⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inr hm, hs⟩
      · rintro (ha | ⟨rfl | hm, hs⟩)
        · exact Or.inl ha
        · exact absurd hs hx
        · exact Or.inr ⟨hm, hs⟩

theorem testBit_maskOfFinset (S : Finset (Fin 7)) (u : Fin 7) :
    (maskOfFinset S).testBit u.val = decide (u ∈ S) := by
  apply Bool.eq_iff_iff.mpr
  unfold maskOfFinset
  rw [testBit_maskOfFinset_aux]
  simp

theorem finsetOfMask_maskOfFinset (S : Finset (Fin 7)) :
    finsetOfMask (maskOfFinset S) = S := by
  ext u
  simp [finsetOfMask, testBit_maskOfFinset]

theorem maskOfFinset_finsetOfMask (m : Fin 128) :
    maskOfFinset (finsetOfMask m.val) = m.val := by
  have h : ∀ k : Fin 128,
      ((List.finRange 7).foldl
        (fun acc u => if k.val.testBit u.val = true then acc ||| (1 <<< u.val) else acc) 0) =
      k.val := by
    decide
  simpa [maskOfFinset, finsetOfMask] using h m

/-- One BFS expansion step inside mask `m` along `T`-edges. -/
def bfsStep (m cur : Nat) : Nat :=
  let add0 := if cur.testBit 0 then adjTMask 0 else 0
  let add1 := if cur.testBit 1 then adjTMask 1 else 0
  let add2 := if cur.testBit 2 then adjTMask 2 else 0
  let add3 := if cur.testBit 3 then adjTMask 3 else 0
  let add4 := if cur.testBit 4 then adjTMask 4 else 0
  let add5 := if cur.testBit 5 then adjTMask 5 else 0
  let add6 := if cur.testBit 6 then adjTMask 6 else 0
  cur ||| ((add0 ||| add1 ||| add2 ||| add3 ||| add4 ||| add5 ||| add6) &&& m)

/-- Lowest set bit of a 7-bit mask `m`. -/
def lowestBit7 (m : Nat) : Nat :=
  if m.testBit 0 then 1
  else if m.testBit 1 then 2
  else if m.testBit 2 then 4
  else if m.testBit 3 then 8
  else if m.testBit 4 then 16
  else if m.testBit 5 then 32
  else if m.testBit 6 then 64
  else 0

/-- 6-step BFS reachability component from the lowest vertex in `m`. -/
def bfsReach (m : Nat) : Nat :=
  let s0 := lowestBit7 m
  let s1 := bfsStep m s0
  let s2 := bfsStep m s1
  let s3 := bfsStep m s2
  let s4 := bfsStep m s3
  let s5 := bfsStep m s4
  bfsStep m s5

/-- Fast decidable connectivity test for a 7-bit mask `m` (`m < 128`). -/
def isConnMask (m : Nat) : Bool :=
  bfsReach m == m

private lemma testBit_bfsStep_iff (m cur : Nat) (v : Fin 7) :
    (bfsStep m cur).testBit v.val = true ↔
      cur.testBit v.val = true ∨
        (m.testBit v.val = true ∧ ∃ u : Fin 7, cur.testBit u.val = true ∧ adjTBool u v = true) := by
  unfold bfsStep
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (h | ⟨hadd, hm⟩)
    · exact Or.inl h
    · right
      refine ⟨hm, ?_⟩
      rcases hadd with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · split at h0
        · rename_i hc0; exact ⟨0, hc0, h0⟩
        · simp at h0
      · split at h1
        · rename_i hc1; exact ⟨1, hc1, h1⟩
        · simp at h1
      · split at h2
        · rename_i hc2; exact ⟨2, hc2, h2⟩
        · simp at h2
      · split at h3
        · rename_i hc3; exact ⟨3, hc3, h3⟩
        · simp at h3
      · split at h4
        · rename_i hc4; exact ⟨4, hc4, h4⟩
        · simp at h4
      · split at h5
        · rename_i hc5; exact ⟨5, hc5, h5⟩
        · simp at h5
      · split at h6
        · rename_i hc6; exact ⟨6, hc6, h6⟩
        · simp at h6
  · rintro (h | ⟨hm, u, hu, hadj⟩)
    · exact Or.inl h
    · right
      refine ⟨?_, hm⟩
      fin_cases u
      · left; left; left; left; left; left; simp only [hu, ↓reduceIte]; exact hadj
      · left; left; left; left; left; right; simp only [hu, ↓reduceIte]; exact hadj
      · left; left; left; left; right; simp only [hu, ↓reduceIte]; exact hadj
      · left; left; left; right; simp only [hu, ↓reduceIte]; exact hadj
      · left; left; right; simp only [hu, ↓reduceIte]; exact hadj
      · left; right; simp only [hu, ↓reduceIte]; exact hadj
      · right; simp only [hu, ↓reduceIte]; exact hadj

private lemma bfsStep_reach {S : Finset (Fin 7)} {u0 : Fin 7} {cur : Nat}
    (hsub : ∀ w : Fin 7, cur.testBit w.val = true → w ∈ S)
    (hcur : ∀ w : Fin 7, cur.testBit w.val = true →
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adjT x y) u0 w) :
    (∀ w : Fin 7, (bfsStep (maskOfFinset S) cur).testBit w.val = true → w ∈ S) ∧
    (∀ w : Fin 7, (bfsStep (maskOfFinset S) cur).testBit w.val = true →
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adjT x y) u0 w) := by
  constructor
  · intro w hw
    rw [testBit_bfsStep_iff] at hw
    rcases hw with hw | ⟨hwm, _⟩
    · exact hsub w hw
    · rw [testBit_maskOfFinset] at hwm
      exact of_decide_eq_true hwm
  · intro w hw
    rw [testBit_bfsStep_iff] at hw
    rcases hw with hw | ⟨hwm, u, hu, hadj⟩
    · exact hcur w hw
    · rw [testBit_maskOfFinset] at hwm
      exact Relation.ReflTransGen.tail (hcur u hu)
        ⟨hsub u hu, of_decide_eq_true hwm, (adjT_iff_adjTBool u w).mpr hadj⟩

private lemma lowestBit7_unique (m : Fin 128) (hm : m.val ≠ 0) :
    ∃ u0 : Fin 7, m.val.testBit u0.val = true ∧
      ∀ w : Fin 7, (lowestBit7 m.val).testBit w.val = true ↔ w = u0 := by
  have h : ∀ k : Fin 128, k.val ≠ 0 →
      (List.finRange 7).any (fun u0 =>
        k.val.testBit u0.val &&
        (List.finRange 7).all (fun w => (lowestBit7 k.val).testBit w.val == (w == u0))) = true := by
    decide
  have h1 := h m hm
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨u0, hu0, hall⟩
  exact ⟨u0, hu0, fun w => by rw [hall w trivial]; simp⟩

private lemma reflTransGen_symm {S : Finset (Fin 7)} {u v : Fin 7}
    (h : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adjT x y) u v) :
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adjT x y) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, adjT_symm hstep.2.2⟩ ih

theorem isConnMask_true_imp_connected (S : Finset (Fin 7))
    (hconn : isConnMask (maskOfFinset S) = true) : ConnectedInT S := by
  have hlt := maskOfFinset_lt S
  by_cases hm0 : maskOfFinset S = 0
  · intro u hu
    have ht := testBit_maskOfFinset S u
    rw [hm0] at ht
    simp [hu] at ht
  · rcases lowestBit7_unique ⟨maskOfFinset S, hlt⟩ hm0 with ⟨u0, hu0m, hu0uniq⟩
    have hu0S : u0 ∈ S := by
      have ht := testBit_maskOfFinset S u0
      rw [hu0m] at ht
      exact of_decide_eq_true ht.symm
    have h0sub : ∀ w : Fin 7, (lowestBit7 (maskOfFinset S)).testBit w.val = true → w ∈ S := by
      intro w hw; rw [(hu0uniq w).mp hw]; exact hu0S
    have h0reach : ∀ w : Fin 7, (lowestBit7 (maskOfFinset S)).testBit w.val = true →
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adjT x y) u0 w := by
      intro w hw; rw [(hu0uniq w).mp hw]
    have h1 := bfsStep_reach h0sub h0reach
    have h2 := bfsStep_reach h1.1 h1.2
    have h3 := bfsStep_reach h2.1 h2.2
    have h4 := bfsStep_reach h3.1 h3.2
    have h5 := bfsStep_reach h4.1 h4.2
    have h6 := bfsStep_reach h5.1 h5.2
    have hreq : bfsReach (maskOfFinset S) = maskOfFinset S := by
      simpa [isConnMask] using hconn
    have hall : ∀ w ∈ S,
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adjT x y) u0 w := by
      intro w hw
      have hbit : (bfsReach (maskOfFinset S)).testBit w.val = true := by
        rw [hreq, testBit_maskOfFinset]; simp [hw]
      exact h6.2 w hbit
    intro u hu v hv
    exact Relation.ReflTransGen.trans (reflTransGen_symm (hall u hu)) (hall v hv)

theorem isConnMask_false_imp_not_connected (S : Finset (Fin 7))
    (hdis : isConnMask (maskOfFinset S) = false) : ¬ ConnectedInT S := by
  have hlt := maskOfFinset_lt S
  have hfixed : ∀ k : Fin 128, bfsStep k.val (bfsReach k.val) = bfsReach k.val := by decide
  have hsep : ∀ k : Fin 128, isConnMask k.val = false →
      (List.finRange 7).any (fun u =>
        (List.finRange 7).any (fun v =>
          k.val.testBit u.val && k.val.testBit v.val &&
          (bfsReach k.val).testBit u.val && !(bfsReach k.val).testBit v.val)) = true := by
    decide
  have hs := hsep ⟨maskOfFinset S, hlt⟩ hdis
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.not_eq_true'] at hs
  rcases hs with ⟨u, v, ⟨⟨⟨hu, hv⟩, huR⟩, hvR⟩⟩
  have huS : u ∈ S := of_decide_eq_true ((testBit_maskOfFinset S u).symm.trans hu)
  have hvS : v ∈ S := of_decide_eq_true ((testBit_maskOfFinset S v).symm.trans hv)
  intro hconn
  have hpath := hconn u huS v hvS
  have hclosed : ∀ x y : Fin 7,
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adjT a b) x y →
      (bfsReach (maskOfFinset S)).testBit x.val = true →
      (bfsReach (maskOfFinset S)).testBit y.val = true := by
    intro x y hxy hxR
    induction hxy with
    | refl => exact hxR
    | @tail a b _ hstep ih =>
      have hb_m : (maskOfFinset S).testBit b.val = true := by
        rw [testBit_maskOfFinset]; simp [hstep.2.1]
      have hstep' :
          (bfsStep (maskOfFinset S) (bfsReach (maskOfFinset S))).testBit b.val = true := by
        rw [testBit_bfsStep_iff]
        exact Or.inr ⟨hb_m, a, ih, (adjT_iff_adjTBool a b).mp hstep.2.2⟩
      rw [hfixed ⟨maskOfFinset S, hlt⟩] at hstep'
      exact hstep'
  have hvR' := hclosed u v hpath huR
  rw [hvR] at hvR'
  exact Bool.false_ne_true hvR'

theorem isConnMask_iff_connected (S : Finset (Fin 7)) :
    isConnMask (maskOfFinset S) = true ↔ ConnectedInT S := by
  cases hc : isConnMask (maskOfFinset S)
  · simp [isConnMask_false_imp_not_connected S hc]
  · simp [isConnMask_true_imp_connected S hc]

/-! ### Fast computational representation of the 16-vertex seed graph `H` -/

/-- Exact 7-bit face-pair mask for each of the 21 edges of `H` (`0` = non-edge). -/
private def seedEdgeMaskFast (x y : Fin 16) : Nat :=
  let a := min x.val y.val
  let b := max x.val y.val
  match a, b with
  | 0, 4 => 68
  | 0, 7 => 72
  | 0, 12 => 12
  | 1, 3 => 6
  | 1, 6 => 10
  | 1, 12 => 12
  | 2, 3 => 18
  | 2, 10 => 3
  | 2, 11 => 17
  | 3, 13 => 20
  | 4, 9 => 80
  | 4, 13 => 20
  | 5, 6 => 34
  | 5, 8 => 33
  | 5, 10 => 3
  | 6, 14 => 40
  | 7, 14 => 40
  | 7, 15 => 96
  | 8, 9 => 65
  | 8, 15 => 96
  | 9, 11 => 17
  | _, _ => 0

private def seedStepFast (x y : Fin 16) : Option (Finset (Fin 7)) :=
  let m := seedEdgeMaskFast x y
  if m == 0 then none else some (finsetOfMask m)

private lemma seedStepType_eq_fast : ∀ x y : Fin 16, seedStepType x y = seedStepFast x y := by
  decide

private def adjHFast (x y : Fin 16) : Bool :=
  seedEdgeMaskFast x y != 0

private lemma adjH_iff_fast (x y : Fin 16) : adjH x y ↔ adjHFast x y = true := by
  unfold adjH adjHFast
  rw [seedStepType_eq_fast x y]
  unfold seedStepFast
  cases h : (seedEdgeMaskFast x y == 0) <;> simp [bne, h]

private def adjFaceFast (a : Fin 7) (x y : Fin 16) : Bool :=
  (seedEdgeMaskFast x y).testBit a.val

private lemma adjFace_iff_fast (a : Fin 7) (x y : Fin 16) :
    (∃ S, seedStepType x y = some S ∧ a ∈ S) ↔ adjFaceFast a x y = true := by
  rw [seedStepType_eq_fast x y]
  unfold seedStepFast adjFaceFast
  by_cases h0 : seedEdgeMaskFast x y = 0
  · simp [h0]
  · simp [h0, finsetOfMask]

/-- 16-bit BFS step along a boolean adjacency relation on `Fin 16`. -/
private def reach16Step (r : Fin 16 → Fin 16 → Bool) (cur : Nat) : Nat :=
  (List.finRange 16).foldl
    (fun acc y =>
      if cur.testBit y.val ||
         (List.finRange 16).any (fun x => cur.testBit x.val && r x y)
      then acc ||| (1 <<< y.val) else acc)
    0

private lemma testBit_reach16Step_aux (r : Fin 16 → Fin 16 → Bool) (cur : Nat)
    (l : List (Fin 16)) (acc : Nat) (v : Fin 16) :
    (l.foldl
      (fun a y =>
        if cur.testBit y.val ||
           (List.finRange 16).any (fun x => cur.testBit x.val && r x y)
        then a ||| (1 <<< y.val) else a) acc).testBit v.val = true ↔
      acc.testBit v.val = true ∨
        (v ∈ l ∧
          (cur.testBit v.val = true ∨ ∃ x : Fin 16, cur.testBit x.val = true ∧ r x v = true)) := by
  induction l generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hc : (cur.testBit y.val ||
        (List.finRange 16).any (fun x => cur.testBit x.val && r x y)) = true
    · simp only [hc, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true] at hc
      constructor
      · rintro ((ha | hval) | ⟨hmem, hcond⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inl (Fin.ext hval), (Fin.ext hval) ▸ hc⟩
        · exact Or.inr ⟨Or.inr hmem, hcond⟩
      · rintro (ha | ⟨rfl | hmem, hcond⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hmem, hcond⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true] at hc
      constructor
      · rintro (ha | ⟨hmem, hcond⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inr hmem, hcond⟩
      · rintro (ha | ⟨rfl | hmem, hcond⟩)
        · exact Or.inl ha
        · exact absurd hcond hc
        · exact Or.inr ⟨hmem, hcond⟩

private lemma testBit_reach16Step (r : Fin 16 → Fin 16 → Bool) (cur : Nat) (v : Fin 16) :
    (reach16Step r cur).testBit v.val = true ↔
      cur.testBit v.val = true ∨ ∃ x : Fin 16, cur.testBit x.val = true ∧ r x v = true := by
  unfold reach16Step
  rw [testBit_reach16Step_aux]
  simp

private def reach16Iter (r : Fin 16 → Fin 16 → Bool) : Nat → Nat → Nat
  | 0, cur => cur
  | k + 1, cur => reach16Iter r k (reach16Step r cur)

private lemma reach16Iter_sound {r : Fin 16 → Fin 16 → Bool} {P : Fin 16 → Fin 16 → Prop}
    (hr : ∀ x y, r x y = true → P x y) (x0 : Fin 16) :
    ∀ k cur,
      (∀ v : Fin 16, cur.testBit v.val = true → Relation.ReflTransGen P x0 v) →
      ∀ v : Fin 16, (reach16Iter r k cur).testBit v.val = true → Relation.ReflTransGen P x0 v
  | 0, _, hcur, v, hv => hcur v hv
  | k + 1, cur, hcur, v, hv => by
    apply reach16Iter_sound hr x0 k (reach16Step r cur) _ v hv
    intro w hw
    rw [testBit_reach16Step] at hw
    rcases hw with hw | ⟨u, hu, hru⟩
    · exact hcur w hw
    · exact Relation.ReflTransGen.tail (hcur u hu) (hr u w hru)

private lemma reach16_from_single {r : Fin 16 → Fin 16 → Bool} {P : Fin 16 → Fin 16 → Prop}
    (hr : ∀ x y, r x y = true → P x y) (x0 y : Fin 16) (k : Nat)
    (hbit : (reach16Iter r k (1 <<< x0.val)).testBit y.val = true) :
    Relation.ReflTransGen P x0 y := by
  apply reach16Iter_sound hr x0 k (1 <<< x0.val) _ y hbit
  intro v hv
  have hEq : v = x0 := Fin.ext ((testBit_one_shiftLeft x0.val v.val).mp hv)
  rw [hEq]

/-! ### Proof of `GeometrySection1` -/

/-- Exact popcount of a 7-bit mask `m`. -/
private def popcount7 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0)

private lemma card_eq_popcount7 (S : Finset (Fin 7)) :
    S.card = popcount7 (maskOfFinset S) := by
  have h1 : S.card = ∑ u : Fin 7, if u ∈ S then 1 else 0 := by
    rw [Finset.sum_boole]
    simp
  rw [h1]
  unfold popcount7
  have hbit : ∀ u : Fin 7, (maskOfFinset S).testBit u.val = true ↔ u ∈ S := fun u => by
    rw [testBit_maskOfFinset]; simp
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
  have h0 := hbit 0
  have h1' := hbit 1
  have h2 := hbit 2
  have h3 := hbit 3
  have h4 := hbit 4
  have h5 := hbit 5
  have h6 := hbit 6
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1' h2
  change (if (0 : Fin 7) ∈ S then 1 else 0) +
      ((if (1 : Fin 7) ∈ S then 1 else 0) +
      ((if (2 : Fin 7) ∈ S then 1 else 0) +
      ((if (3 : Fin 7) ∈ S then 1 else 0) +
      ((if (4 : Fin 7) ∈ S then 1 else 0) +
      ((if (5 : Fin 7) ∈ S then 1 else 0) +
      (if (6 : Fin 7) ∈ S then 1 else 0)))))) = _
  simp only [← h0, ← h1', ← h2, ← h3, ← h4, ← h5, ← h6]
  change (if (maskOfFinset S).testBit 0 = true then 1 else 0) +
      ((if (maskOfFinset S).testBit 1 = true then 1 else 0) +
      ((if (maskOfFinset S).testBit 2 = true then 1 else 0) +
      ((if (maskOfFinset S).testBit 3 = true then 1 else 0) +
      ((if (maskOfFinset S).testBit 4 = true then 1 else 0) +
      ((if (maskOfFinset S).testBit 5 = true then 1 else 0) +
      (if (maskOfFinset S).testBit 6 = true then 1 else 0)))))) = _
  omega

private lemma cut_eq_mask (A : Finset (Fin 7)) :
    (∑ u ∈ A, ∑ v ∈ Finset.univ \ A, multT' u v) =
      ∑ u : Fin 7, ∑ v : Fin 7,
        if (maskOfFinset A).testBit u.val && !(maskOfFinset A).testBit v.val
        then multT'Nat u v else 0 := by
  have h1 : (∑ u ∈ A, ∑ v ∈ Finset.univ \ A, multT' u v) =
      ∑ u : Fin 7, ∑ v : Fin 7, if u ∈ A ∧ v ∉ A then multT' u v else 0 := by
    have hA : A = Finset.univ.filter (fun u : Fin 7 => u ∈ A) := by ext u; simp
    have hB : Finset.univ \ A = Finset.univ.filter (fun v : Fin 7 => v ∉ A) := by
      ext v; simp [Finset.mem_sdiff]
    rw [hB]
    conv_lhs => rw [hA]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ A
    · simp only [hu, ↓reduceIte, true_and]
      rw [Finset.sum_filter]
      rw [← hA]
    · simp [hu]
  rw [h1]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [multT'_eq_multT'Nat, testBit_maskOfFinset, testBit_maskOfFinset]
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]

private lemma induced_eq_mask (A : Finset (Fin 7)) :
    (∑ u ∈ A, ∑ v ∈ A, if u.val < v.val then multT' u v else 0) =
      ∑ u : Fin 7, ∑ v : Fin 7,
        if u.val < v.val ∧ (maskOfFinset A).testBit u.val = true ∧
           (maskOfFinset A).testBit v.val = true
        then multT'Nat u v else 0 := by
  have h1 : (∑ u ∈ A, ∑ v ∈ A, if u.val < v.val then multT' u v else 0) =
      ∑ u : Fin 7, ∑ v : Fin 7, if u ∈ A ∧ v ∈ A ∧ u.val < v.val then multT' u v else 0 := by
    have hA : A = Finset.univ.filter (fun u : Fin 7 => u ∈ A) := by ext u; simp
    conv_lhs => rw [hA]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ A
    · simp only [hu, ↓reduceIte, true_and]
      conv_lhs => rw [hA]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ A <;> simp [hv]
    · simp [hu]
  rw [h1]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [multT'_eq_multT'Nat, testBit_maskOfFinset, testBit_maskOfFinset]
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> by_cases hlt : u.val < v.val <;>
    simp [hu, hv, hlt]

private lemma geometry_faces_T :
    open Classical in
    (∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val ∧ adjT u v then 1 else 0) = 15 ∧
    (∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val then multT' u v else 0) = 21 ∧
    (∀ v : Fin 7, (∑ u : Fin 7, multT' v u) = 6) ∧
    (∀ v : Fin 7, 4 ≤ (Finset.univ.filter (fun u => adjT v u)).card) ∧
    (∀ A : Finset (Fin 7), 2 ≤ A.card → A.card ≤ 5 →
      8 ≤ ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, multT' u v) ∧
    (∃ A : Finset (Fin 7), A.card = 2 ∧
      (∑ u ∈ A, ∑ v ∈ Finset.univ \ A, multT' u v) = 8) ∧
    (∀ A : Finset (Fin 7), A.card = 3 → ∃ u ∈ A, ∃ v ∈ A, adjT u v) ∧
    (¬ adjT 1 6) ∧
    (∀ A : Finset (Fin 7), A.card = 4 → ConnectedInT A) ∧
    (∀ A : Finset (Fin 7), A.card = 3 →
      (∑ u ∈ A, ∑ v ∈ A, if u.val < v.val then multT' u v else 0) ≤ 5) ∧
    (Finset.univ.filter (fun S : Finset (Fin 7) => 1 ≤ S.card ∧ S.card ≤ 3)).card = 63 ∧
    (∀ u v : Fin 7, adjT u v →
      (Finset.univ.filter (fun S : Finset (Fin 7) =>
        1 ≤ S.card ∧ S.card ≤ 3 ∧ u ∈ S ∧ v ∈ S)).card = 6) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 15 simple edges in T
    have hrew : (∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val ∧ adjT u v then (1 : Nat) else 0) =
        ∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val ∧ adjTBool u v = true then 1 else 0 := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      simp only [adjT_iff_adjTBool]
    rw [hrew]; decide
  · -- 21 multigraph edges in T'
    have hrew : (∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val then multT' u v else 0) =
        ∑ u : Fin 7, ∑ v : Fin 7, if u.val < v.val then multT'Nat u v else 0 := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      simp only [multT'_eq_multT'Nat]
    rw [hrew]; decide
  · -- Every face has perimeter 6 in T'
    intro v
    have hrew : (∑ u : Fin 7, multT' v u) = ∑ u : Fin 7, multT'Nat v u :=
      Finset.sum_congr rfl (fun u _ => multT'_eq_multT'Nat v u)
    rw [hrew]
    have hcheck : ∀ w : Fin 7, (∑ u : Fin 7, multT'Nat w u) = 6 := by decide
    exact hcheck v
  · -- Every face has degree ≥ 4 in T
    intro v
    have hrew : (Finset.univ.filter (fun u => adjT v u)) =
        Finset.univ.filter (fun u => adjTBool v u = true) := by
      ext u; simp [adjT_iff_adjTBool]
    rw [hrew]
    have hcheck : ∀ w : Fin 7, 4 ≤ (Finset.univ.filter (fun u => adjTBool w u = true)).card := by
      decide
    exact hcheck v
  · -- Minimum cut with both sides ≥ 2 has size ≥ 8
    intro A h2 h5
    rw [cut_eq_mask A]
    rw [card_eq_popcount7 A] at h2 h5
    have hcheck : ∀ m : Fin 128, 2 ≤ popcount7 m.val → popcount7 m.val ≤ 5 →
        8 ≤ ∑ u : Fin 7, ∑ v : Fin 7,
          if m.val.testBit u.val && !m.val.testBit v.val then multT'Nat u v else 0 := by
      decide
    exact hcheck ⟨maskOfFinset A, maskOfFinset_lt A⟩ h2 h5
  · -- Cut of size 8 attained by {0, 1}
    refine ⟨{0, 1}, by decide, ?_⟩
    rw [cut_eq_mask ({0, 1} : Finset (Fin 7))]
    have hm : maskOfFinset ({0, 1} : Finset (Fin 7)) = 3 := by decide
    rw [hm]; decide
  · -- Independence number of T ≤ 2 (every 3-subset contains an edge of T)
    intro A h3
    rw [card_eq_popcount7 A] at h3
    have hcheck : ∀ m : Fin 128, popcount7 m.val = 3 →
        (List.finRange 7).any (fun u =>
          (List.finRange 7).any (fun v =>
            m.val.testBit u.val && m.val.testBit v.val && adjTBool u v)) = true := by
      decide
    have h1 := hcheck ⟨maskOfFinset A, maskOfFinset_lt A⟩ h3
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at h1
    rcases h1 with ⟨u, v, ⟨hu, hv⟩, hadj⟩
    exact ⟨u, of_decide_eq_true ((testBit_maskOfFinset A u).symm.trans hu),
      v, of_decide_eq_true ((testBit_maskOfFinset A v).symm.trans hv),
      (adjT_iff_adjTBool u v).mpr hadj⟩
  · -- {1, 6} is independent
    rw [adjT_iff_adjTBool]; decide
  · -- Every 4-subset is connected in T
    intro A h4
    rw [card_eq_popcount7 A] at h4
    apply isConnMask_true_imp_connected
    have hcheck : ∀ m : Fin 128, popcount7 m.val = 4 → isConnMask m.val = true := by decide
    exact hcheck ⟨maskOfFinset A, maskOfFinset_lt A⟩ h4
  · -- Three faces induce at most 5 edges of T'
    intro A h3
    rw [induced_eq_mask A]
    rw [card_eq_popcount7 A] at h3
    have hcheck : ∀ m : Fin 128, popcount7 m.val = 3 →
        (∑ u : Fin 7, ∑ v : Fin 7,
          if u.val < v.val ∧ m.val.testBit u.val = true ∧ m.val.testBit v.val = true
          then multT'Nat u v else 0) ≤ 5 := by
      decide
    exact hcheck ⟨maskOfFinset A, maskOfFinset_lt A⟩ h3
  · -- 63 masks of size 1..3
    have hcard :
        (Finset.univ.filter (fun S : Finset (Fin 7) => 1 ≤ S.card ∧ S.card ≤ 3)).card =
        (Finset.univ.filter (fun m : Fin 128 =>
          1 ≤ popcount7 m.val ∧ popcount7 m.val ≤ 3)).card := by
      apply Finset.card_bij (fun S _ => ⟨maskOfFinset S, maskOfFinset_lt S⟩)
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        rw [← card_eq_popcount7 S]; exact hS
      · intro S₁ _ S₂ _ h
        have hval : maskOfFinset S₁ = maskOfFinset S₂ := congrArg Fin.val h
        rw [← finsetOfMask_maskOfFinset S₁, ← finsetOfMask_maskOfFinset S₂, hval]
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨finsetOfMask m.val, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [card_eq_popcount7, maskOfFinset_finsetOfMask m]; exact hm
        · exact Fin.ext (maskOfFinset_finsetOfMask m)
    rw [hcard]; decide
  · -- Each edge of T is contained in 6 masks of size 1..3
    intro u v huv
    rw [adjT_iff_adjTBool] at huv
    have hcard :
        (Finset.univ.filter (fun S : Finset (Fin 7) =>
          1 ≤ S.card ∧ S.card ≤ 3 ∧ u ∈ S ∧ v ∈ S)).card =
        (Finset.univ.filter (fun m : Fin 128 =>
          1 ≤ popcount7 m.val ∧ popcount7 m.val ≤ 3 ∧
          m.val.testBit u.val = true ∧ m.val.testBit v.val = true)).card := by
      apply Finset.card_bij (fun S _ => ⟨maskOfFinset S, maskOfFinset_lt S⟩)
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        rw [← card_eq_popcount7 S, testBit_maskOfFinset, testBit_maskOfFinset]
        simp [hS]
      · intro S₁ _ S₂ _ h
        have hval : maskOfFinset S₁ = maskOfFinset S₂ := congrArg Fin.val h
        rw [← finsetOfMask_maskOfFinset S₁, ← finsetOfMask_maskOfFinset S₂, hval]
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨finsetOfMask m.val, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [card_eq_popcount7, maskOfFinset_finsetOfMask m]
          simp [finsetOfMask, hm]
        · exact Fin.ext (maskOfFinset_finsetOfMask m)
    rw [hcard]
    have hcheck : ∀ a b : Fin 7, adjTBool a b = true →
        (Finset.univ.filter (fun m : Fin 128 =>
          1 ≤ popcount7 m.val ∧ popcount7 m.val ≤ 3 ∧
          m.val.testBit a.val = true ∧ m.val.testBit b.val = true)).card = 6 := by
      decide
    exact hcheck u v huv
private def flipFaceMask (m : Nat) : Nat :=
  (if m.testBit 0 then 32 else 0) |||
  (if m.testBit 1 then 64 else 0) |||
  (if m.testBit 2 then 4 else 0) |||
  (if m.testBit 3 then 16 else 0) |||
  (if m.testBit 4 then 8 else 0) |||
  (if m.testBit 5 then 1 else 0) |||
  (if m.testBit 6 then 2 else 0)

private lemma image_flipFace_finsetOfMask (m : Fin 128) :
    (finsetOfMask m.val).image flipFace = finsetOfMask (flipFaceMask m.val) := by
  ext v
  simp only [Finset.mem_image, finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbit : ∀ (k : Fin 128) (w : Fin 7),
      (flipFaceMask k.val).testBit w.val = k.val.testBit (flipFace w).val := by decide
  rw [hbit m v]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [flipFace_invol]; exact hu
  · intro hv
    exact ⟨flipFace v, hv, flipFace_invol v⟩

private lemma geometry_seed_H :
    open Classical in
    (∑ x : Fin 16, ∑ y : Fin 16, if x.val < y.val ∧ adjH x y then (1 : Nat) else 0) = 21 ∧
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
    seedStepType 5 8 = some {0, 5} ∧ tauH 5 = 8 := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Seed graph H has 21 edges
    have hrew : (∑ x : Fin 16, ∑ y : Fin 16, if x.val < y.val ∧ adjH x y then (1 : Nat) else 0) =
        ∑ x : Fin 16, ∑ y : Fin 16, if x.val < y.val ∧ adjHFast x y = true then 1 else 0 := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      simp only [adjH_iff_fast]
    rw [hrew]; decide
  · -- H is connected (diameter ≤ 6, check from 0 using symmetry)
    have hreach0 : ∀ v : Fin 16, Relation.ReflTransGen adjH 0 v := by
      intro v
      apply reach16_from_single (r := adjHFast) (P := adjH)
        (fun a b h => (adjH_iff_fast a b).mpr h) 0 v 6
      have hcheck : ∀ w : Fin 16, (reach16Iter adjHFast 6 (1 <<< 0)).testBit w.val = true := by
        decide
      exact hcheck v
    have hsymH : ∀ a b : Fin 16, adjH a b → adjH b a := by
      intro a b hab
      rw [adjH_iff_fast] at hab ⊢
      have hcheck : ∀ u v : Fin 16, adjHFast u v = adjHFast v u := by decide
      rw [hcheck]; exact hab
    have hrev :
        ∀ a b : Fin 16, Relation.ReflTransGen adjH a b → Relation.ReflTransGen adjH b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymH _ _ hstep) ih
    intro x y
    exact Relation.ReflTransGen.trans (hrev 0 x (hreach0 x)) (hreach0 y)
  · -- H is bipartite with leftH
    intro x y hxy
    rw [adjH_iff_fast] at hxy
    have hcheck : ∀ a b : Fin 16, adjHFast a b = true → (a ∈ leftH) ≠ (b ∈ leftH) := by decide
    exact hcheck x y hxy
  · -- Degrees of H are [3]*10 + [2]*6
    intro x
    have hrew : (Finset.univ.filter (fun y => adjH x y)) =
        Finset.univ.filter (fun y => adjHFast x y = true) := by
      ext y; simp [adjH_iff_fast]
    rw [hrew]
    have hcheck : ∀ a : Fin 16,
        (Finset.univ.filter (fun y => adjHFast a y = true)).card =
          if a.val < 10 then 3 else 2 := by
      decide
    exact hcheck x
  · -- 7 facial 6-cycles in H
    intro a
    dsimp only
    have hEqEdge : ∀ x y : Fin 16,
        (∃ S, seedStepType x y = some S ∧ a ∈ S) ↔ adjFaceFast a x y = true :=
      adjFace_iff_fast a
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hrew :
          (∑ x : Fin 16, ∑ y : Fin 16,
            if x.val < y.val ∧ ∃ S, seedStepType x y = some S ∧ a ∈ S then (1 : Nat) else 0) =
          ∑ x : Fin 16, ∑ y : Fin 16,
            if x.val < y.val ∧ adjFaceFast a x y = true then 1 else 0 := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        simp only [hEqEdge]
      rw [hrew]
      have hcheck : ∀ f : Fin 7,
          (∑ x : Fin 16, ∑ y : Fin 16,
            if x.val < y.val ∧ adjFaceFast f x y = true then (1 : Nat) else 0) = 6 := by
        decide
      exact hcheck a
    · have hrew :
          (Finset.univ.filter (fun x : Fin 16 => ∃ y, ∃ S, seedStepType x y = some S ∧ a ∈ S)) =
          Finset.univ.filter
            (fun x : Fin 16 => (List.finRange 16).any (fun y => adjFaceFast a x y) = true) := by
        ext x; simp [hEqEdge]
      rw [hrew]
      have hcheck : ∀ f : Fin 7,
          (Finset.univ.filter (fun x : Fin 16 =>
            (List.finRange 16).any (fun y => adjFaceFast f x y) = true)).card = 6 := by
        decide
      exact hcheck a
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx' : (List.finRange 16).any (fun y => adjFaceFast a x y) = true := by
        rcases hx with ⟨y, hy⟩
        exact List.any_eq_true.mpr ⟨y, List.mem_finRange y, (hEqEdge x y).mp hy⟩
      have hrew :
          (Finset.univ.filter (fun y : Fin 16 => ∃ S, seedStepType x y = some S ∧ a ∈ S)) =
          Finset.univ.filter (fun y : Fin 16 => adjFaceFast a x y = true) := by
        ext y; simp [hEqEdge]
      rw [hrew]
      have hcheck : ∀ (f : Fin 7) (v : Fin 16),
          (List.finRange 16).any (fun y => adjFaceFast f v y) = true →
          (Finset.univ.filter (fun y : Fin 16 => adjFaceFast f v y = true)).card = 2 := by
        decide
      exact hcheck a x hx'
    · intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hx' : (List.finRange 16).any (fun z => adjFaceFast a x z) = true := by
        rcases hx with ⟨z, hz⟩
        exact List.any_eq_true.mpr ⟨z, List.mem_finRange z, (hEqEdge x z).mp hz⟩
      have hy' : (List.finRange 16).any (fun z => adjFaceFast a y z) = true := by
        rcases hy with ⟨z, hz⟩
        exact List.any_eq_true.mpr ⟨z, List.mem_finRange z, (hEqEdge y z).mp hz⟩
      apply reach16_from_single (r := adjFaceFast a)
        (P := fun u v => ∃ S, seedStepType u v = some S ∧ a ∈ S)
        (fun u v h => (hEqEdge u v).mpr h) x y 4
      have hcheck : ∀ (f : Fin 7) (u v : Fin 16),
          (List.finRange 16).any (fun z => adjFaceFast f u z) = true →
          (List.finRange 16).any (fun z => adjFaceFast f v z) = true →
          (reach16Iter (adjFaceFast f) 4 (1 <<< u.val)).testBit v.val = true := by
        decide
      exact hcheck a x y hx' hy'
  · -- tauH involution
    intro x; fin_cases x <;> decide
  · -- tauH swaps bipartition sides
    intro x; fin_cases x <;> decide
  · -- tauH induces flipFace on seedStepType
    intro x y
    rw [seedStepType_eq_fast, seedStepType_eq_fast]
    have hcheck : ∀ a b : Fin 16,
        seedEdgeMaskFast (tauH a) (tauH b) = flipFaceMask (seedEdgeMaskFast a b) := by
      decide
    have h0 : ∀ m : Fin 128, (flipFaceMask m.val == 0) = (m.val == 0) := by decide
    have hlt : ∀ a b : Fin 16, seedEdgeMaskFast a b < 128 := by decide
    unfold seedStepFast
    dsimp only
    rw [hcheck x y, h0 ⟨seedEdgeMaskFast x y, hlt x y⟩]
    cases (seedEdgeMaskFast x y == 0)
    · simp [image_flipFace_finsetOfMask ⟨seedEdgeMaskFast x y, hlt x y⟩]
    · simp
  · -- seedStepType 5 8 = some {0, 5}
    decide
  · -- tauH 5 = 8
    decide

/-- Proof of all §1 structural facts for `T`, `T'`, and `H`. -/
theorem geometry_section1 : GeometrySection1 := by
  classical
  have hT := geometry_faces_T
  have hH := geometry_seed_H
  refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2,
    hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1,
    hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1,
    hH.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2⟩

end CubicCensus
