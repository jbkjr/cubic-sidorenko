import Mm.CubicCensus.Catalog

/-! Normalization of arbitrary labelings and counting set partitions. -/

namespace CubicCensus

/-! ### RGS completeness for arbitrary maps `φ : Fin 7 → α` -/

/-- Find first index of `x` in `l`, or `l.length` if absent. -/
def indexOfOrLen {α : Type*} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else indexOfOrLen x ys + 1

private lemma indexOfOrLen_le {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    indexOfOrLen x l ≤ l.length := by
  induction l with
  | nil => simp [indexOfOrLen]
  | cons y ys ih =>
    unfold indexOfOrLen
    split
    · omega
    · simp only [List.length_cons]; omega

private lemma indexOfOrLen_eq_len_iff {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    indexOfOrLen x l = l.length ↔ x ∉ l := by
  induction l with
  | nil => simp [indexOfOrLen]
  | cons y ys ih =>
    unfold indexOfOrLen
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, ih]

private lemma getElem_indexOfOrLen {α : Type*} [DecidableEq α] {x : α} {l : List α}
    (hx : x ∈ l) :
    ∃ hlt : indexOfOrLen x l < l.length, l[indexOfOrLen x l] = x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    unfold indexOfOrLen
    by_cases hxy : x = y
    · subst hxy; exact ⟨by simp, by simp⟩
    · have hxs : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
      rcases ih hxs with ⟨hlt, heq⟩
      refine ⟨by simp [hxy]; omega, ?_⟩
      simp [hxy, heq]

/-- Construct the RGS suffix and final distinct-value table from a list `xs`. -/
def rgsBuild {α : Type*} [DecidableEq α] : List α → List α → List Nat × List α
  | seen, [] => ([], seen)
  | seen, x :: xs =>
    let idx := indexOfOrLen x seen
    let seen' := if idx = seen.length then seen ++ [x] else seen
    let res := rgsBuild seen' xs
    (idx :: res.1, res.2)

/-- Canonical RGS of a function `φ : Fin 7 → α`. -/
def rgsOfFun {α : Type*} [DecidableEq α] (φ : Fin 7 → α) : List Nat :=
  (rgsBuild [] ((List.finRange 7).map φ)).1

/-- Distinct values seen in order of first appearance by `φ : Fin 7 → α`. -/
def seenOfFun {α : Type*} [DecidableEq α] (φ : Fin 7 → α) : List α :=
  (rgsBuild [] ((List.finRange 7).map φ)).2

private lemma rgsBuild_mem_genRGS {α : Type*} [DecidableEq α] (seen xs : List α) :
    (rgsBuild seen xs).1 ∈ genRGS xs.length seen.length := by
  induction xs generalizing seen with
  | nil => simp [rgsBuild, genRGS]
  | cons x xs ih =>
    unfold rgsBuild genRGS
    simp only [List.length_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨indexOfOrLen x seen, Nat.lt_succ_of_le (indexOfOrLen_le x seen), ?_⟩
    refine ⟨(rgsBuild (if indexOfOrLen x seen = seen.length then seen ++ [x] else seen) xs).1,
      ?_, rfl⟩
    by_cases heq : indexOfOrLen x seen = seen.length
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      have hlen : (seen ++ [x]).length = seen.length + 1 := by simp
      rw [← hlen]
      exact ih (seen ++ [x])
    · have hne : (indexOfOrLen x seen == seen.length) = false := beq_false_of_ne heq
      simp only [heq, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih seen

private lemma mem_genRGS_succ {k nextId : Nat} {x : List Nat}
    (h : x ∈ genRGS (k + 1) nextId) :
    ∃ v ≤ nextId, ∃ rest ∈ genRGS k (if v = nextId then nextId + 1 else nextId),
      x = v :: rest := by
  unfold genRGS at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  rcases h with ⟨v, hv, rest, hrest, rfl⟩
  refine ⟨v, Nat.le_of_lt_succ hv, rest, ?_, rfl⟩
  by_cases hveq : v = nextId
  · simp only [hveq, beq_self_eq_true, ↓reduceIte] at hrest ⊢; exact hrest
  · have hbf : (v == nextId) = false := beq_false_of_ne hveq
    simp only [hveq, hbf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢; exact hrest

private lemma genRGS6_mem_allRGS7 {rest : List Nat} (h : rest ∈ genRGS 6 1) :
    (0 :: rest) ∈ allRGS7 := by
  unfold allRGS7 rgsB0 rgsB1 rgsB2 rgsB3 rgsB4 rgsB5 rgsB6 rgsB7
  simp only [List.mem_append, List.mem_map, or_assoc]
  rcases mem_genRGS_succ h with ⟨v1, hv1, r1, hr1, rfl⟩
  match v1, hv1, hr1 with
  | 0, _, hr1 =>
    rw [ite_eq_right (by decide : (0 : Nat) ≠ 1)] at hr1
    rcases mem_genRGS_succ hr1 with ⟨v2, hv2, r2, hr2, rfl⟩
    match v2, hv2, hr2 with
    | 0, _, hr2 =>
      rw [ite_eq_right (by decide : (0 : Nat) ≠ 1)] at hr2
      left; exact ⟨r2, hr2, rfl⟩
    | 1, _, hr2 =>
      rw [ite_eq_left rfl] at hr2
      right; left; exact ⟨r2, hr2, rfl⟩
    | _ + 2, hv2, _ => omega
  | 1, _, hr1 =>
    rw [ite_eq_left rfl] at hr1
    rcases mem_genRGS_succ hr1 with ⟨v2, hv2, r2, hr2, rfl⟩
    match v2, hv2, hr2 with
    | 0, _, hr2 =>
      rw [ite_eq_right (by decide : (0 : Nat) ≠ 2)] at hr2
      right; right; left; exact ⟨r2, hr2, rfl⟩
    | 1, _, hr2 =>
      rw [ite_eq_right (by decide : (1 : Nat) ≠ 2)] at hr2
      right; right; right; left; exact ⟨r2, hr2, rfl⟩
    | 2, _, hr2 =>
      rw [ite_eq_left rfl] at hr2
      rcases mem_genRGS_succ hr2 with ⟨v3, hv3, r3, hr3, rfl⟩
      match v3, hv3, hr3 with
      | 0, _, hr3 =>
        rw [ite_eq_right (by decide : (0 : Nat) ≠ 3)] at hr3
        right; right; right; right; left; exact ⟨r3, hr3, rfl⟩
      | 1, _, hr3 =>
        rw [ite_eq_right (by decide : (1 : Nat) ≠ 3)] at hr3
        right; right; right; right; right; left; exact ⟨r3, hr3, rfl⟩
      | 2, _, hr3 =>
        rw [ite_eq_right (by decide : (2 : Nat) ≠ 3)] at hr3
        right; right; right; right; right; right; left; exact ⟨r3, hr3, rfl⟩
      | 3, _, hr3 =>
        rw [ite_eq_left rfl] at hr3
        right; right; right; right; right; right; right; exact ⟨r3, hr3, rfl⟩
      | _ + 4, hv3, _ => omega
    | _ + 3, hv2, _ => omega
  | _ + 2, hv1, _ => omega

theorem rgsOfFun_mem_allRGS7 {α : Type*} [DecidableEq α] (φ : Fin 7 → α) :
    rgsOfFun φ ∈ allRGS7 := by
  unfold rgsOfFun
  have hfin : (List.finRange 7).map φ = φ 0 :: ((List.finRange 6).map (fun i => φ i.succ)) := by
    simp [List.finRange_succ]
  rw [hfin]
  unfold rgsBuild
  simp only [indexOfOrLen, List.length_nil, ↓reduceIte, List.nil_append]
  apply genRGS6_mem_allRGS7
  have h := rgsBuild_mem_genRGS [φ 0] ((List.finRange 6).map (fun i => φ i.succ))
  simpa only [List.length_map, List.length_finRange, List.length_singleton] using h

private lemma rgsBuild_props {α : Type*} [DecidableEq α] (seen xs : List α)
    (hnodup : seen.Nodup) :
    let res := rgsBuild seen xs
    res.1.length = xs.length ∧
    res.2.Nodup ∧
    (∀ y, y ∈ res.2 ↔ y ∈ seen ∨ y ∈ xs) ∧
    (∀ i (hi : i < seen.length), ∃ h2 : i < res.2.length, res.2[i] = seen[i]) ∧
    (∀ i (hi1 : i < res.1.length) (hi2 : i < xs.length),
      ∃ hlt : res.1[i] < res.2.length, res.2[res.1[i]] = xs[i]) := by
  induction xs generalizing seen with
  | nil =>
    refine ⟨rfl, hnodup, by simp [rgsBuild], fun i hi => ⟨hi, rfl⟩,
      fun i hi1 => by simp [rgsBuild] at hi1⟩
  | cons x xs ih =>
    unfold rgsBuild
    dsimp only
    let idx := indexOfOrLen x seen
    let seen' := if idx = seen.length then seen ++ [x] else seen
    have hnodup' : seen'.Nodup := by
      dsimp only [seen']
      split
      · rename_i heq
        have hnot : x ∉ seen := (indexOfOrLen_eq_len_iff x seen).mp heq
        exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton x,
          fun a ha b hb hEq => by
            subst hEq; simp only [List.mem_singleton] at hb; subst hb; exact hnot ha⟩
      · exact hnodup
    have hmem' : ∀ y, y ∈ seen' ↔ y ∈ seen ∨ y = x := by
      intro y
      dsimp only [seen']
      split
      · simp
      · rename_i hne
        have hx : x ∈ seen := by
          by_contra hnot
          exact hne ((indexOfOrLen_eq_len_iff x seen).mpr hnot)
        constructor
        · exact Or.inl
        · rintro (hy | rfl)
          · exact hy
          · exact hx
    have hpref' : ∀ i (hi : i < seen.length), ∃ h' : i < seen'.length, seen'[i] = seen[i] := by
      intro i hi
      dsimp only [seen']
      split
      · exact ⟨by simp; omega, List.getElem_append_left hi⟩
      · exact ⟨hi, rfl⟩
    have hidx' : ∃ hlt : idx < seen'.length, seen'[idx] = x := by
      dsimp only [seen', idx]
      split
      · rename_i heq
        refine ⟨by simp; omega, ?_⟩
        simp [heq]
      · rename_i hne
        have hx : x ∈ seen := by
          by_contra hnot
          exact hne ((indexOfOrLen_eq_len_iff x seen).mpr hnot)
        exact getElem_indexOfOrLen hx
    have ⟨hlen, hnd2, hmem2, hpref2, hget2⟩ := ih seen' hnodup'
    refine ⟨congrArg Nat.succ hlen, hnd2, ?_, ?_, ?_⟩
    · intro y; rw [hmem2, hmem', List.mem_cons]; tauto
    · intro i hi
      rcases hpref' i hi with ⟨h', heq'⟩
      rcases hpref2 i h' with ⟨h2, heq2⟩
      exact ⟨h2, heq2.trans heq'⟩
    · intro i hi1 hi2
      cases i with
      | zero =>
        rcases hidx' with ⟨h', heq'⟩
        rcases hpref2 idx h' with ⟨h2, heq2⟩
        exact ⟨h2, heq2.trans heq'⟩
      | succ j =>
        exact hget2 j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private def CodeFacts {α : Type*} (φ : Fin 7 → α) (r : List Nat) (xs : List α) : Prop :=
  xs.Nodup ∧
  (∀ y, y ∈ xs ↔ y ∈ ([] : List α) ∨ y ∈ (List.finRange 7).map φ) ∧
  rgsNumBlocks r = xs.length ∧
  ∀ u : Fin 7, ∃ hlt : r.getD u.val 7 < xs.length, xs[r.getD u.val 7]'hlt = φ u

private lemma codeFacts {α : Type*} [DecidableEq α] (φ : Fin 7 → α) :
    CodeFacts φ (rgsOfFun φ) (seenOfFun φ) := by
  have hh := rgsBuild_props ([] : List α) ((List.finRange 7).map φ) List.nodup_nil
  unfold rgsOfFun seenOfFun
  generalize rgsBuild ([] : List α) ((List.finRange 7).map φ) = pair at hh ⊢
  rcases pair with ⟨r, xs⟩
  dsimp only at hh ⊢
  rcases hh with ⟨hlen,hnd,hmem,_,hget⟩
  have hrlen : r.length = 7 := by simpa using hlen
  have hgetD : ∀ u : Fin 7,
      ∃ hlt : r.getD u.val 7 < xs.length,
        xs[r.getD u.val 7]'hlt = φ u := by
    intro u
    have hu : u.val < ((List.finRange 7).map φ).length := by simp
    have hu1 : u.val < r.length := by omega
    rcases hget u.val hu1 hu with ⟨hlt, heq⟩
    have hgd : r.getD u.val 7 = r[u.val]'(by omega) := by simp [List.getD, hrlen, u.isLt]
    have hmap : ((List.finRange 7).map φ)[u.val]'hu = φ u := by simp
    refine ⟨by rw [hgd]; exact hlt, ?_⟩
    simp only [hgd]
    exact heq.trans hmap
  have hnum_eq : rgsNumBlocks r = xs.length := by
    have hpos : 0 < xs.length := by rcases hgetD 0 with ⟨hlt, _⟩; omega
    have hle : r.foldl max 0 < xs.length := by
      have hfold : ∀ (l : List Nat) (init : Nat), init < xs.length →
          (∀ x ∈ l, x < xs.length) → l.foldl max init < xs.length := by
        intro l; induction l with
        | nil => intro init hi _; exact hi
        | cons a as ih =>
          intro init hi hall
          exact ih (max init a) (Nat.max_lt.mpr ⟨hi, hall a (List.mem_cons_self ..)⟩)
            (fun x hx => hall x (List.mem_cons_of_mem a hx))
      apply hfold r 0 hpos
      intro x hx
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      rcases hgetD ⟨i, by omega⟩ with ⟨hlt, _⟩
      have hgd : r.getD i 7 = r[i]'hi := by simp [List.getD, hi]
      rwa [hgd] at hlt
    have hge : xs.length - 1 ≤ r.foldl max 0 := by
      let k := xs.length - 1
      have hk : k < xs.length := by omega
      have hmemk : xs[k]'hk ∈ xs := List.getElem_mem hk
      rw [hmem] at hmemk
      rcases hmemk with hnil | hmap
      · simp at hnil
      · rcases List.mem_map.mp hmap with ⟨u, _, hu⟩
        rcases hgetD u with ⟨hlt, heq⟩
        have heqk : r.getD u.val 7 = k := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hu)
        have hmemr : k ∈ r := by
          rw [← heqk]
          have hgd : r.getD u.val 7 = r[u.val]'(by omega) := by simp [List.getD, hrlen, u.isLt]
          rw [hgd]; exact List.getElem_mem (by omega)
        have hfold_ge : ∀ (l : List Nat) (init : Nat),
            (∀ x ∈ l, x ≤ l.foldl max init) ∧ init ≤ l.foldl max init := by
          intro l; induction l with
          | nil => intro init; exact ⟨(fun _ h => nomatch h), Nat.le_refl _⟩
          | cons a as ih =>
            intro init
            have ⟨h1, h2⟩ := ih (max init a)
            exact ⟨fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Nat.le_trans (Nat.le_max_right _ _) h2
              · exact h1 x hx',
              Nat.le_trans (Nat.le_max_left _ _) h2⟩
        exact (hfold_ge r 0).1 k hmemr
    unfold rgsNumBlocks; omega
  exact ⟨hnd,hmem,hnum_eq,hgetD⟩

/-- Any surjective `φ : Fin 7 → Fin n` factors through `rgsOfFun φ` via an `Equiv.Perm (Fin n)`. -/
theorem rgsOfFun_perm {n : Nat} (φ : Fin 7 → Fin n) (hsurj : Function.Surjective φ) :
    rgsNumBlocks (rgsOfFun φ) = n ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ u : Fin 7,
      ∃ hlt : (rgsOfFun φ).getD u.val 7 < n,
        φ u = σ ⟨(rgsOfFun φ).getD u.val 7, hlt⟩ := by
  have hs := codeFacts φ
  generalize rgsOfFun φ = r at hs ⊢
  generalize seenOfFun φ = xs at hs
  rcases hs with ⟨hnd,hmem,hnum,hgetD⟩
  have hseen_mem : ∀ y : Fin n, y ∈ xs := by
    intro y
    rw [hmem]
    right
    rcases hsurj y with ⟨u,rfl⟩
    exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
  have hseen_len : xs.length = n := by
    have hto : xs.toFinset = Finset.univ := by ext y; simp [hseen_mem y]
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_univ, Fintype.card_fin]
  let f : Fin n → Fin n := fun i => xs[i.val]'(by omega)
  have hinj : Function.Injective f := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  have hbij : Function.Bijective f := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨hnum.trans hseen_len, Equiv.ofBijective f hbij, fun u => ?_⟩
  rcases hgetD u with ⟨hlt, heq⟩
  exact ⟨by omega, heq.symm⟩

/-! ### Exact count of all set partitions of `Fin 7` (Bell(7) = 877) -/

/-- Set partition of `Fin 7` represented by an RGS `r`. -/
def blocksOfRGS (r : List Nat) : Finset (Finset (Fin 7)) :=
  ((List.range (rgsNumBlocks r)).map (fun b => finsetOfMask (rgsBlockMask r b))).toFinset

theorem testBit_rgsBlockMask (r : List Nat) (b : Nat) (u : Fin 7) :
    (rgsBlockMask r b).testBit u.val = decide (r.getD u.val 7 = b) := by
  unfold rgsBlockMask
  have haux : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a x => if r.getD x 7 == b then a ||| (1 <<< x) else a) acc).testBit u.val
        = true ↔
        acc.testBit u.val = true ∨ (u.val ∈ l ∧ r.getD u.val 7 = b) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hxb : r.getD x 7 = b
      · have hxb' : (r.getD x 7 == b) = true := beq_iff_eq.mpr hxb
        simp only [hxb', ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
        have hsh : (1 <<< x).testBit u.val = true ↔ u.val = x := by
          rw [Nat.testBit_shiftLeft]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · intro ⟨hge, h1⟩
            cases hd : u.val - x with
            | zero => omega
            | succ d => rw [hd, Nat.testBit_succ] at h1; simp at h1
          · rintro rfl; exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩
        rw [hsh]
        constructor
        · rintro ((ha | rfl) | ⟨hm, hb⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inl rfl, hxb⟩
          · exact Or.inr ⟨Or.inr hm, hb⟩
        · rintro (ha | ⟨rfl | hm, hb⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hm, hb⟩
      · have hxb' : (r.getD x 7 == b) = false := beq_false_of_ne hxb
        simp only [hxb', Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (ha | ⟨hm, hb⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hm, hb⟩
        · rintro (ha | ⟨rfl | hm, hb⟩)
          · exact Or.inl ha
          · exact absurd hb hxb
          · exact Or.inr ⟨hm, hb⟩
  apply Bool.eq_iff_iff.mpr
  rw [haux]
  simp [List.mem_range, u.isLt]

theorem mem_finsetOfMask_rgsBlockMask (r : List Nat) (b : Nat) (u : Fin 7) :
    u ∈ finsetOfMask (rgsBlockMask r b) ↔ r.getD u.val 7 = b := by
  simp [finsetOfMask, testBit_rgsBlockMask]

private def rgsEntryValid (r : List Nat) : Bool :=
  r.length == 7 &&
  r == rgsOfFun (fun u : Fin 7 => r.getD u.val 7) &&
  (List.range (rgsNumBlocks r)).all (fun b => rgsBlockMask r b != 0 && rgsBlockMask r b < 128) &&
  (List.range 7).all (fun u => r.getD u 7 < rgsNumBlocks r)

private def rgsBranchValid (l : List (List Nat)) : Bool :=
  l.all rgsEntryValid

private theorem bv0 : rgsBranchValid rgsB0 = true := by decide
private theorem bv1 : rgsBranchValid rgsB1 = true := by decide
private theorem bv2 : rgsBranchValid rgsB2 = true := by decide
private theorem bv3 : rgsBranchValid rgsB3 = true := by decide
private theorem bv4 : rgsBranchValid rgsB4 = true := by decide
private theorem bv5 : rgsBranchValid rgsB5 = true := by decide
private theorem bv6 : rgsBranchValid rgsB6 = true := by decide
private theorem bv7 : rgsBranchValid rgsB7 = true := by decide

theorem allRGS7_valid {r : List Nat} (hr : r ∈ allRGS7) :
    r.length = 7 ∧
    r = rgsOfFun (fun u : Fin 7 => r.getD u.val 7) ∧
    (∀ b < rgsNumBlocks r, rgsBlockMask r b ≠ 0 ∧ rgsBlockMask r b < 128) ∧
    (∀ u < 7, r.getD u 7 < rgsNumBlocks r) := by
  have h1 : ∀ {l : List (List Nat)}, rgsBranchValid l = true → r ∈ l → rgsEntryValid r = true := by
    intro l hv hmem
    exact List.all_eq_true.mp hv r hmem
  have ht : rgsEntryValid r = true := by
    unfold allRGS7 at hr
    simp only [List.mem_append, or_assoc] at hr
    rcases hr with h | h | h | h | h | h | h | h
    · exact h1 bv0 h
    · exact h1 bv1 h
    · exact h1 bv2 h
    · exact h1 bv3 h
    · exact h1 bv4 h
    · exact h1 bv5 h
    · exact h1 bv6 h
    · exact h1 bv7 h
  unfold rgsEntryValid at ht
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, bne_iff_ne,
    decide_eq_true_eq] at ht
  exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩

theorem rgsBuild_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : Fin 7 → α) (g : Fin 7 → β)
    (hsame : ∀ u v : Fin 7, f u = f v ↔ g u = g v) :
    rgsOfFun f = rgsOfFun g := by
  have hbuild : ∀ (l s₁ s₂ : List (Fin 7)),
      ∀ hs : s₁.length = s₂.length,
      (∀ i (hi : i < s₁.length), ∀ u : Fin 7,
        f u = f s₁[i] ↔ g u = g (s₂[i]'(Nat.lt_of_lt_of_eq hi hs))) →
      (rgsBuild (s₁.map f) (l.map f)).1 = (rgsBuild (s₂.map g) (l.map g)).1 := by
    intro l
    induction l with
    | nil => intro _ _ _ _; rfl
    | cons u us ih =>
      intro s₁ s₂ hslen hcorr
      simp only [List.map_cons, rgsBuild]
      have hidx_eq : indexOfOrLen (f u) (s₁.map f) = indexOfOrLen (g u) (s₂.map g) := by
        clear ih
        induction s₁ generalizing s₂ with
        | nil => cases s₂ with | nil => rfl | cons _ _ => simp at hslen
        | cons a as iha =>
          cases s₂ with
          | nil => simp at hslen
          | cons b bs =>
            simp only [List.map_cons, indexOfOrLen]
            have h0 := hcorr 0 (by simp) u
            simp only [List.getElem_cons_zero] at h0
            by_cases ha : f u = f a
            · simp [ha, h0.mp ha]
            · have hb : g u ≠ g b := fun h => ha (h0.mpr h)
              simp only [ha, hb, ↓reduceIte]
              congr 1
              exact iha bs (Nat.succ.inj hslen)
                (fun i hi w => hcorr (i + 1) (Nat.succ_lt_succ hi) w)
      rw [hidx_eq]
      congr 1
      by_cases hnew : indexOfOrLen (g u) (s₂.map g) = s₂.length
      · simp only [List.length_map, hnew, hslen, ↓reduceIte]
        have hm1 : s₁.map f ++ [f u] = (s₁ ++ [u]).map f := by simp
        have hm2 : s₂.map g ++ [g u] = (s₂ ++ [u]).map g := by simp
        rw [hm1, hm2]
        apply ih (s₁ ++ [u]) (s₂ ++ [u]) (by simp [hslen])
        intro i hi w
        by_cases hil : i < s₁.length
        · simp only [List.getElem_append_left hil,
            List.getElem_append_left (by omega : i < s₂.length)]
          exact hcorr i hil w
        · have hieq : i = s₁.length := by simp at hi; omega
          subst hieq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_singleton]
          have heq2 : (s₂ ++ [u])[s₁.length]'(by simp [hslen]) = u := by simp [hslen]
          rw [heq2]
          exact hsame w u
      · have h1 : indexOfOrLen (g u) (s₂.map g) ≠ (s₁.map f).length := by simp [hslen, hnew]
        have h2 : indexOfOrLen (g u) (s₂.map g) ≠ (s₂.map g).length := by simp [hnew]
        simp only [h1, h2, ↓reduceIte]
        exact ih s₁ s₂ hslen hcorr
  exact hbuild (List.finRange 7) [] [] rfl (fun _ hi => nomatch hi)

private lemma rgs_eq_of_blocksOfRGS_eq {r₁ r₂ : List Nat}
    (h1 : r₁ ∈ allRGS7) (h2 : r₂ ∈ allRGS7)
    (heq : blocksOfRGS r₁ = blocksOfRGS r₂) : r₁ = r₂ := by
  have v1 := allRGS7_valid h1
  have v2 := allRGS7_valid h2
  have hsame : ∀ u v : Fin 7,
      r₁.getD u.val 7 = r₁.getD v.val 7 ↔ r₂.getD u.val 7 = r₂.getD v.val 7 := by
    intro u v
    constructor
    · intro huv
      have hmem : finsetOfMask (rgsBlockMask r₁ (r₁.getD u.val 7)) ∈ blocksOfRGS r₁ := by
        unfold blocksOfRGS
        simp only [List.mem_toFinset, List.mem_map, List.mem_range]
        exact ⟨r₁.getD u.val 7, v1.2.2.2 u.val u.isLt, rfl⟩
      rw [heq] at hmem
      unfold blocksOfRGS at hmem
      simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨b, _, hb⟩
      have hu : u ∈ finsetOfMask (rgsBlockMask r₂ b) := by
        rw [hb, mem_finsetOfMask_rgsBlockMask]
      have hv : v ∈ finsetOfMask (rgsBlockMask r₂ b) := by
        rw [hb, mem_finsetOfMask_rgsBlockMask]; exact huv.symm
      rw [mem_finsetOfMask_rgsBlockMask] at hu hv
      exact hu.trans hv.symm
    · intro huv
      have hmem : finsetOfMask (rgsBlockMask r₂ (r₂.getD u.val 7)) ∈ blocksOfRGS r₂ := by
        unfold blocksOfRGS
        simp only [List.mem_toFinset, List.mem_map, List.mem_range]
        exact ⟨r₂.getD u.val 7, v2.2.2.2 u.val u.isLt, rfl⟩
      rw [← heq] at hmem
      unfold blocksOfRGS at hmem
      simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨b, _, hb⟩
      have hu : u ∈ finsetOfMask (rgsBlockMask r₁ b) := by
        rw [hb, mem_finsetOfMask_rgsBlockMask]
      have hv : v ∈ finsetOfMask (rgsBlockMask r₁ b) := by
        rw [hb, mem_finsetOfMask_rgsBlockMask]; exact huv.symm
      rw [mem_finsetOfMask_rgsBlockMask] at hu hv
      exact hu.trans hv.symm
  rw [v1.2.1, v2.2.1]
  exact rgsBuild_congr _ _ hsame

private lemma blocksOfRGS_isSetPartition {r : List Nat} (hr : r ∈ allRGS7) :
    IsSetPartition (blocksOfRGS r) := by
  have hv := allRGS7_valid hr
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    unfold blocksOfRGS at hB
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hB
    rcases hB with ⟨b, hb, rfl⟩
    have ⟨hnz, hlt⟩ := hv.2.2.1 b hb
    have hall : ∀ m : Fin 128, m.val ≠ 0 →
        (List.finRange 7).any (fun u => m.val.testBit u.val) = true := by decide
    rcases List.any_eq_true.mp (hall ⟨rgsBlockMask r b, hlt⟩ hnz) with ⟨u, _, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    unfold blocksOfRGS at hB₁ hB₂
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hB₁ hB₂
    rcases hB₁ with ⟨b₁, _, rfl⟩
    rcases hB₂ with ⟨b₂, _, rfl⟩
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [mem_finsetOfMask_rgsBlockMask] at hu₁ hu₂
    have hb : b₁ = b₂ := hu₁.symm.trans hu₂
    subst hb
    exact hne rfl
  · ext u
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    refine ⟨finsetOfMask (rgsBlockMask r (r.getD u.val 7)), ?_, ?_⟩
    · unfold blocksOfRGS
      simp only [List.mem_toFinset, List.mem_map, List.mem_range]
      exact ⟨r.getD u.val 7, hv.2.2.2 u.val u.isLt, rfl⟩
    · rw [mem_finsetOfMask_rgsBlockMask]

private lemma exists_rgs_of_setPartition {P : Finset (Finset (Fin 7))} (hP : IsSetPartition P) :
    ∃ r ∈ allRGS7, blocksOfRGS r = P := by
  classical
  have huniq : ∀ u : Fin 7, ∃! B, B ∈ P ∧ u ∈ B := by
    intro u
    have hu : u ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ u
    rcases Finset.mem_biUnion.mp hu with ⟨B, hBP, huB⟩
    refine ⟨B, ⟨hBP, huB⟩, ?_⟩
    rintro B' ⟨hB'P, huB'⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 B' hB'P B hBP hne) huB' huB
  let φ : Fin 7 → Finset (Fin 7) := fun u => Classical.choose (huniq u)
  have hφ_spec : ∀ u, φ u ∈ P ∧ u ∈ φ u := fun u => (Classical.choose_spec (huniq u)).1
  have hφ_eq : ∀ u B, B ∈ P → u ∈ B → φ u = B := fun u B hB hu =>
    ((Classical.choose_spec (huniq u)).2 B ⟨hB, hu⟩).symm
  let r := rgsOfFun φ
  have hr : r ∈ allRGS7 := rgsOfFun_mem_allRGS7 φ
  refine ⟨r, hr, ?_⟩
  have hs := codeFacts φ
  change CodeFacts φ r (seenOfFun φ) at hs
  generalize seenOfFun φ = xs at hs
  rcases hs with ⟨hnd, hmem, hnum_eq, hgetD⟩
  ext B
  unfold blocksOfRGS
  simp only [List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' : b < xs.length := by omega
    have hBmem : xs[b]'hb' ∈ P := by
      have hm : xs[b]'hb' ∈ xs := List.getElem_mem hb'
      rw [hmem] at hm
      rcases hm with hnil | hmap
      · simp at hnil
      · rcases List.mem_map.mp hmap with ⟨w, _, hw⟩
        rw [← hw]; exact (hφ_spec w).1
    have hB_eq : finsetOfMask (rgsBlockMask r b) = xs[b]'hb' := by
      ext u
      rw [mem_finsetOfMask_rgsBlockMask]
      rcases hgetD u with ⟨hlt, heq⟩
      constructor
      · intro hrb
        have : φ u = xs[b]'hb' := by simp only [← heq, hrb]
        rw [← this]; exact (hφ_spec u).2
      · intro hu
        have hφu : φ u = xs[b]'hb' := hφ_eq u _ hBmem hu
        exact (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hφu)
    rw [hB_eq]; exact hBmem
  · intro hBP
    rcases hP.1 B hBP with ⟨u, huB⟩
    have hφu : φ u = B := hφ_eq u B hBP huB
    rcases hgetD u with ⟨hlt, heq⟩
    refine ⟨r.getD u.val 7, by omega, ?_⟩
    ext v
    rw [mem_finsetOfMask_rgsBlockMask]
    rcases hgetD v with ⟨hltv, heqv⟩
    constructor
    · intro hrv
      have hφv : φ v = B := by simp only [← heqv, ← hφu, ← heq, hrv]
      rw [← hφv]; exact (hφ_spec v).2
    · intro hvB
      have hφv : φ v = B := hφ_eq v B hBP hvB
      exact (List.Nodup.getElem_inj_iff hnd).mp (heqv.trans (hφv.trans (hφu.symm.trans heq.symm)))

/-- Proof that the number of set partitions of `Fin 7` is Bell(7) = 877. -/
theorem bell7_set_partitions :
    ∃ S : Finset (Finset (Finset (Fin 7))), (∀ P, P ∈ S ↔ IsSetPartition P) ∧ S.card = 877 := by
  refine ⟨(allRGS7.map blocksOfRGS).toFinset, ?_, ?_⟩
  · intro P
    constructor
    · intro hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      rcases hP with ⟨r, hr, rfl⟩
      exact blocksOfRGS_isSetPartition hr
    · intro hP
      simp only [List.mem_toFinset, List.mem_map]
      exact exists_rgs_of_setPartition hP
  · have hnodup : (allRGS7.map blocksOfRGS).Nodup := by
      rw [List.nodup_map_iff_inj_on allRGS7_nodup]
      intro r₁ hr₁ r₂ hr₂ heq
      exact rgs_eq_of_blocksOfRGS_eq hr₁ hr₂ heq
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, allRGS7_length]

end CubicCensus
