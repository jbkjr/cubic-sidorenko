import Mm.CubicCensus.Challenge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
Bitpacked mask operations, branch-and-bound certificate checker `checkCert`,
and full kernel-checked soundness proof (`checkCert_sound`) for the elementary
insertion-cost recurrence of `writeup/cubic-parity.md` §3.
-/

namespace CubicCensus

/-! ### Pair indexing and bitpacked masks -/

/-- Canonical index `0..14` for unordered distinct pairs `{i, j}` with `i, j < 6`. -/
def pairIdx (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  b * (b - 1) / 2 + a

/-- Extract the 4-bit rank mask for pair `{i, j}` from a bitpacked `Nat`. -/
def getMask (masks i j : Nat) : Nat :=
  (masks >>> (4 * pairIdx i j)) &&& 15

/-- Replace the 4-bit mask at slot `idx` with `m &&& 15`. -/
def setMaskIdx (masks idx m : Nat) : Nat :=
  let old := (masks >>> (4 * idx)) &&& 15
  masks ^^^ ((old ^^^ (m &&& 15)) <<< (4 * idx))

/-- Extract the 8-bit edge weight for pair `{i, j}` from `WPack`. -/
def getW (WPack i j : Nat) : Nat :=
  (WPack >>> (8 * pairIdx i j)) &&& 255

/-- Minimum rank allowed by a 4-bit mask `m`. -/
def minMaskVal (m : Nat) : Nat :=
  if m.testBit 0 then 0
  else if m.testBit 1 then 1
  else if m.testBit 2 then 2
  else if m.testBit 3 then 3
  else 4

/-- Sound lower bound on `∑_{i < j} W(i, j) * K(i, j)` from `masks`. -/
def wLB (n WPack masks : Nat) : Nat :=
  (List.range n).foldl
    (fun acc j =>
      (List.range j).foldl
        (fun acc2 i => acc2 + getW WPack i j * minMaskVal (getMask masks i j))
        acc)
    0

/-- Predicate that a rank matrix `K` agrees with bitpacked `masks` on all `i < j`. -/
def MasksMatch {n : Nat} (masks : Nat) (K : Fin n → Fin n → Fin 4) : Prop :=
  ∀ i j : Fin n, i.val < j.val → (getMask masks i.val j.val).testBit (K i j).val = true

private lemma pairIdx_symm (i j : Nat) : pairIdx i j = pairIdx j i := by
  unfold pairIdx
  rw [Nat.min_comm, Nat.max_comm]

private lemma pairIdx_inj {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (heq : pairIdx a b = pairIdx c d) : a = c ∧ b = d := by
  have h1 : pairIdx a b = b * (b - 1) / 2 + a := by
    unfold pairIdx; rw [Nat.min_eq_left (Nat.le_of_lt hab), Nat.max_eq_right (Nat.le_of_lt hab)]
  have h2 : pairIdx c d = d * (d - 1) / 2 + c := by
    unfold pairIdx; rw [Nat.min_eq_left (Nat.le_of_lt hcd), Nat.max_eq_right (Nat.le_of_lt hcd)]
  rw [h1, h2] at heq
  have htri : ∀ x y : Nat, x < y → x * (x - 1) / 2 + x ≤ y * (y - 1) / 2 := by
    intro x y hxy
    have hstep : ∀ k : Nat, k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      intro k
      cases k with
      | zero => rfl
      | succ m =>
        have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide)]
    have hmono : ∀ p q : Nat, p ≤ q → p * (p - 1) / 2 ≤ q * (q - 1) / 2 := by
      intro p q hpq
      exact Nat.div_le_div_right (Nat.mul_le_mul hpq (Nat.sub_le_sub_right hpq 1))
    calc
      x * (x - 1) / 2 + x = (x + 1) * x / 2 := hstep x
      _ = (x + 1) * ((x + 1) - 1) / 2 := by rw [Nat.add_sub_cancel]
      _ ≤ y * (y - 1) / 2 := hmono (x + 1) y hxy
  have hbd : b = d := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle := htri b d hlt
      omega
    · have hle := htri d b hgt
      omega
  subst hbd
  exact ⟨by omega, rfl⟩

private lemma testBit_and_15 (x r : Nat) (hr : r < 4) :
    (x &&& 15).testBit r = x.testBit r := by
  rw [Nat.testBit_and]
  have h15 : (15 : Nat).testBit r = true := by
    match r with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
  rw [h15, Bool.and_true]

private lemma testBit_and_15_ge (x r : Nat) (hr : 4 ≤ r) :
    (x &&& 15).testBit r = false := by
  rw [Nat.testBit_and]
  have h15 : (15 : Nat).testBit r = false :=
    Nat.testBit_lt_two_pow (by
      have hpow : 16 ≤ 2 ^ r := calc
        16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      omega)
  rw [h15, Bool.and_false]

private lemma testBit_getMask (masks i j r : Nat) (hr : r < 4) :
    (getMask masks i j).testBit r = masks.testBit (4 * pairIdx i j + r) := by
  unfold getMask
  rw [testBit_and_15 _ _ hr, Nat.testBit_shiftRight]

private lemma testBit_setMaskIdx_same (masks idx m r : Nat) (hr : r < 4) :
    (setMaskIdx masks idx m).testBit (4 * idx + r) = m.testBit r := by
  unfold setMaskIdx
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  have hge : 4 * idx ≤ 4 * idx + r := Nat.le_add_right _ _
  have hsub : 4 * idx + r - 4 * idx = r := Nat.add_sub_cancel_left _ _
  simp only [hge, decide_true, Bool.true_and, hsub, Nat.testBit_xor,
    testBit_and_15 _ _ hr, Nat.testBit_shiftRight]
  cases masks.testBit (4 * idx + r) <;> cases m.testBit r <;> decide

private lemma testBit_setMaskIdx_ne (masks idx k m r : Nat) (hr : r < 4) (hne : k ≠ idx) :
    (setMaskIdx masks idx m).testBit (4 * k + r) = masks.testBit (4 * k + r) := by
  unfold setMaskIdx
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hlt : k < idx
  · have hnot : ¬ (4 * idx ≤ 4 * k + r) := by omega
    simp [hnot]
  · have hgt : idx < k := by omega
    have hge4 : 4 ≤ 4 * k + r - 4 * idx := by omega
    rw [Nat.testBit_xor, testBit_and_15_ge _ _ hge4, testBit_and_15_ge _ _ hge4]
    simp

theorem getMask_symm (masks i j : Nat) : getMask masks i j = getMask masks j i := by
  unfold getMask
  rw [pairIdx_symm]

theorem getMask_lt_16 (masks i j : Nat) : getMask masks i j < 16 := by
  unfold getMask
  exact Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)

theorem MasksMatch.testBit_symm {n : Nat} {masks : Nat} {K : Fin n → Fin n → Fin 4}
    (hmatch : MasksMatch masks K) (hsym : ∀ i j, K i j = K j i)
    {i j : Fin n} (hne : i ≠ j) :
    (getMask masks i.val j.val).testBit (K i j).val = true := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hmatch i j hlt
  · rw [getMask_symm, hsym i j]
    exact hmatch j i hgt

theorem MasksMatch.setMask_of_mem {n : Nat} {masks idx m : Nat} {K : Fin n → Fin n → Fin 4}
    (hmatch : MasksMatch masks K)
    (hnew : ∀ i j : Fin n, i.val < j.val → pairIdx i.val j.val = idx →
      m.testBit (K i j).val = true) :
    MasksMatch (setMaskIdx masks idx m) K := by
  intro i j hij
  rw [testBit_getMask _ _ _ _ (K i j).isLt]
  by_cases heq : pairIdx i.val j.val = idx
  · rw [heq, testBit_setMaskIdx_same _ _ _ _ (K i j).isLt]
    exact hnew i j hij heq
  · rw [testBit_setMaskIdx_ne _ _ _ _ _ (K i j).isLt heq]
    have hprev := hmatch i j hij
    rwa [testBit_getMask _ _ _ _ (K i j).isLt] at hprev

/-! ### Triangle reachability on 4-bit masks -/

/-- Exact 4-bit mask of ranks `a ∈ 0..3` forming a valid triangle with some `b ∈ m2, c ∈ m3`. -/
def triReach (m2 m3 : Nat) : Nat :=
  let b0 := (m2 &&& m3) != 0
  let b1 := ((m2 &&& 1) != 0 && (m3 &&& 2) != 0) ||
            ((m2 &&& 2) != 0 && (m3 &&& 7) != 0) ||
            ((m2 &&& 4) != 0 && (m3 &&& 14) != 0) ||
            ((m2 &&& 8) != 0 && (m3 &&& 12) != 0)
  let b2 := ((m2 &&& 1) != 0 && (m3 &&& 4) != 0) ||
            ((m2 &&& 2) != 0 && (m3 &&& 14) != 0) ||
            ((m2 &&& 4) != 0 && (m3 &&& 15) != 0) ||
            ((m2 &&& 8) != 0 && (m3 &&& 14) != 0)
  let b3 := ((m2 &&& 1) != 0 && (m3 &&& 8) != 0) ||
            ((m2 &&& 2) != 0 && (m3 &&& 12) != 0) ||
            ((m2 &&& 4) != 0 && (m3 &&& 14) != 0) ||
            ((m2 &&& 8) != 0 && (m3 &&& 15) != 0)
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) |||
  (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private lemma land_ne_zero_of_testBit {m k r : Nat}
    (hm : m.testBit r = true) (hk : k.testBit r = true) : (m &&& k) != 0 := by
  rw [bne_iff_ne]
  intro h0
  have hb := congrArg (fun x => Nat.testBit x r) h0
  rw [Nat.testBit_and, hm, hk] at hb
  simp at hb

theorem triReach_sound {m2 m3 : Nat} {a b c : Fin 4}
    (h1 : a.val ≤ b.val + c.val) (h2 : b.val ≤ a.val + c.val) (h3 : c.val ≤ a.val + b.val)
    (hb : m2.testBit b.val = true) (hc : m3.testBit c.val = true) :
    (triReach m2 m3).testBit a.val = true := by
  unfold triReach
  fin_cases a
  · fin_cases b <;> fin_cases c <;> dsimp only at h1 h2 h3 hb hc ⊢ <;> (try omega) <;>
      simp only [Nat.testBit_or, Bool.or_eq_true]
    all_goals
      left; left; left
      have hnz : (m2 &&& m3 != 0) = true := land_ne_zero_of_testBit hb hc
      simp only [hnz, ↓reduceIte]; decide
  · fin_cases b <;> fin_cases c <;> dsimp only at h1 h2 h3 hb hc ⊢ <;> (try omega) <;>
      simp only [Nat.testBit_or, Bool.or_eq_true]
    all_goals
      left; left; right
      first
      | (have h1' : (m2 &&& 1 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 2 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 2 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 7 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, or_true, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 4 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 14 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, or_true, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 8 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 12 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, or_true, ↓reduceIte]; decide)
  · fin_cases b <;> fin_cases c <;> dsimp only at h1 h2 h3 hb hc ⊢ <;> (try omega) <;>
      simp only [Nat.testBit_or, Bool.or_eq_true]
    all_goals
      left; right
      first
      | (have h1' : (m2 &&& 1 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 4 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 2 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 14 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, or_true, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 4 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 15 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, or_true, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 8 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 14 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, or_true, ↓reduceIte]; decide)
  · fin_cases b <;> fin_cases c <;> dsimp only at h1 h2 h3 hb hc ⊢ <;> (try omega) <;>
      simp only [Nat.testBit_or, Bool.or_eq_true]
    all_goals
      right
      first
      | (have h1' : (m2 &&& 1 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 8 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 2 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 12 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, or_true, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 4 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 14 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, true_or, or_true, ↓reduceIte]; decide)
      | (have h1' : (m2 &&& 8 != 0) = true := land_ne_zero_of_testBit hb (by decide)
         have h2' : (m3 &&& 15 != 0) = true := land_ne_zero_of_testBit hc (by decide)
         simp only [h1', h2', Bool.and_self, or_true, ↓reduceIte]; decide)

/-- Narrow all three masks on triangle `(a, b, c)` (`a < b < c`). -/
def narrowTriple (masks a b c : Nat) : Nat :=
  let mab := getMask masks a b
  let mac := getMask masks a c
  let mbc := getMask masks b c
  let nab := mab &&& triReach mac mbc
  let nac := mac &&& triReach mab mbc
  let nbc := mbc &&& triReach mab mac
  let m1 := setMaskIdx masks (pairIdx a b) nab
  let m2 := setMaskIdx m1 (pairIdx a c) nac
  setMaskIdx m2 (pairIdx b c) nbc

theorem MasksMatch.narrowTriple_sound {n : Nat} {masks a b c : Nat}
    {K : Fin n → Fin n → Fin 4}
    (hmatch : MasksMatch masks K)
    (hsym : ∀ i j, K i j = K j i)
    (htri : ∀ i j k, (K i k).val ≤ (K i j).val + (K j k).val)
    (hab : a < b) (hbc : b < c) (hc : c < n) :
    MasksMatch (narrowTriple masks a b c) K := by
  let fa : Fin n := ⟨a, by omega⟩
  let fb : Fin n := ⟨b, by omega⟩
  let fc : Fin n := ⟨c, hc⟩
  have h1 : MasksMatch (setMaskIdx masks (pairIdx a b)
      (getMask masks a b &&& triReach (getMask masks a c) (getMask masks b c))) K := by
    apply hmatch.setMask_of_mem
    intro i j hij heq
    have ⟨hi, hj⟩ := pairIdx_inj hij hab heq
    have hfi : i = fa := Fin.ext hi
    have hfj : j = fb := Fin.ext hj
    subst hfi; subst hfj
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨hmatch fa fb hab, ?_⟩
    exact triReach_sound
      (by have h := htri fa fc fb; rw [hsym fc fb] at h; exact h)
      (htri fa fb fc)
      (by have h := htri fb fa fc; rw [hsym fb fa] at h; exact h)
      (hmatch fa fc (Nat.lt_trans hab hbc)) (hmatch fb fc hbc)
  have h2 : MasksMatch (setMaskIdx
      (setMaskIdx masks (pairIdx a b)
        (getMask masks a b &&& triReach (getMask masks a c) (getMask masks b c)))
      (pairIdx a c)
      (getMask masks a c &&& triReach (getMask masks a b) (getMask masks b c))) K := by
    apply h1.setMask_of_mem
    intro i j hij heq
    have ⟨hi, hj⟩ := pairIdx_inj hij (Nat.lt_trans hab hbc) heq
    have hfi : i = fa := Fin.ext hi
    have hfj : j = fc := Fin.ext hj
    subst hfi; subst hfj
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨hmatch fa fc (Nat.lt_trans hab hbc), ?_⟩
    exact triReach_sound
      (htri fa fb fc)
      (by have h := htri fa fc fb; rw [hsym fc fb] at h; exact h)
      (by have h := htri fb fa fc; rw [hsym fb fa] at h; omega)
      (hmatch fa fb hab) (hmatch fb fc hbc)
  apply h2.setMask_of_mem
  intro i j hij heq
  have ⟨hi, hj⟩ := pairIdx_inj hij hbc heq
  have hfi : i = fb := Fin.ext hi
  have hfj : j = fc := Fin.ext hj
  subst hfi; subst hfj
  rw [Nat.testBit_and, Bool.and_eq_true]
  refine ⟨hmatch fb fc hbc, ?_⟩
  exact triReach_sound
    (by have h := htri fb fa fc; rw [hsym fb fa] at h; exact h)
    (by have h := htri fa fc fb; rw [hsym fc fb] at h; omega)
    (by have h := htri fa fb fc; omega)
    (hmatch fa fb hab) (hmatch fa fc (Nat.lt_trans hab hbc))

/-! ### Weight lower bound soundness -/

private lemma minMaskVal_le {m : Nat} {v : Fin 4} (hv : m.testBit v.val = true) :
    minMaskVal m ≤ v.val := by
  unfold minMaskVal
  fin_cases v
  · simp [hv]
  · by_cases h0 : m.testBit 0 = true <;> simp [h0, hv]
  · by_cases h0 : m.testBit 0 = true <;> by_cases h1 : m.testBit 1 = true <;>
      simp [h0, h1, hv]
  · by_cases h0 : m.testBit 0 = true <;> by_cases h1 : m.testBit 1 = true <;>
      by_cases h2 : m.testBit 2 = true <;> simp [h0, h1, h2, hv]

private lemma foldl_add_shift {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private lemma foldl_range_eq_sum (k : Nat) (f : Nat → Nat) :
    (List.range k).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin k, f i.val := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

theorem wLB_le_weight {n : Nat} {WPack masks : Nat}
    {W : Fin n → Fin n → Nat} {K : Fin n → Fin n → Fin 4}
    (hW : ∀ i j : Fin n, i.val < j.val → W i j = getW WPack i.val j.val)
    (hmatch : MasksMatch masks K) :
    wLB n WPack masks ≤
      ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then W i j * (K i j).val else 0 := by
  unfold wLB
  have houter :
      (List.range n).foldl
        (fun acc j =>
          (List.range j).foldl
            (fun acc2 i => acc2 + getW WPack i j * minMaskVal (getMask masks i j))
            acc)
        0 =
      ∑ j : Fin n, ∑ i : Fin j.val,
        getW WPack i.val j.val * minMaskVal (getMask masks i.val j.val) := by
    have hstep :
        (List.range n).foldl
          (fun acc j =>
            (List.range j).foldl
              (fun acc2 i => acc2 + getW WPack i j * minMaskVal (getMask masks i j))
              acc)
          0 =
        (List.range n).foldl
          (fun acc j =>
            acc + (List.range j).foldl
              (fun acc2 i => acc2 + getW WPack i j * minMaskVal (getMask masks i j)) 0)
          0 := by
      congr 1
      funext acc j
      exact foldl_add_shift _ _ _
    rw [hstep, foldl_range_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact foldl_range_eq_sum j.val _
  rw [houter, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have hinner :
      (∑ i : Fin j.val, getW WPack i.val j.val * minMaskVal (getMask masks i.val j.val)) ≤
      ∑ i : Fin j.val, W ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ j *
        (K ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ j).val := by
    apply Finset.sum_le_sum
    intro i _
    have hij : (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin n).val < j.val := i.isLt
    rw [hW ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ j hij]
    exact Nat.mul_le_mul_left _ (minMaskVal_le (hmatch ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ j hij))
  refine Nat.le_trans hinner ?_
  have hfilt :
      (∑ i : Fin n, if i.val < j.val then W i j * (K i j).val else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), W i j * (K i j).val := by
    rw [Finset.sum_filter]
  rw [hfilt]
  apply le_of_eq
  apply Finset.sum_bij (fun (i : Fin j.val) _ => (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin n))
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  · intro b hb
    exact ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro a _; rfl

/-! ### Elementary insertion-cost soundness lemmas -/

/-- Metric properties of a valid rank matrix `K`. -/
structure IsMetric {n : Nat} (K : Fin n → Fin n → Fin 4) : Prop where
  diag : ∀ i, K i i = 0
  symm : ∀ i j, K i j = K j i
  tri : ∀ i j k, (K i k).val ≤ (K i j).val + (K j k).val

private lemma metric_eq_of_zero {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {u v : Fin n} (h0 : (K u v).val = 0) (x : Fin n) : K x u = K x v := by
  apply Fin.ext
  have h1 := hK.tri x v u
  have h2 := hK.tri x u v
  rw [hK.symm v u, h0] at h1
  rw [h0] at h2
  omega

private lemma metric_eq_of_zero_left {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {u v : Fin n} (h0 : (K u v).val = 0) (x : Fin n) : K u x = K v x := by
  rw [hK.symm u x, hK.symm v x]
  exact metric_eq_of_zero hK h0 x

private lemma dedupParentsAux_inv {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    (seen B : List (Fin n))
    (hseen_pw : seen.Pairwise (fun u v => 0 < (K u v).val)) :
    (∀ u ∈ seen, ∃ u' ∈ dedupParentsAux K seen B, (K u u').val = 0) ∧
    (∀ u ∈ B, ∃ u' ∈ dedupParentsAux K seen B, (K u u').val = 0) ∧
    (dedupParentsAux K seen B).Pairwise (fun u v => 0 < (K u v).val) := by
  induction B generalizing seen with
  | nil =>
    unfold dedupParentsAux
    refine ⟨fun u hu => ⟨u, List.mem_reverse.mpr hu, by rw [hK.diag]; rfl⟩,
      (fun _ hu => nomatch hu), ?_⟩
    rw [List.pairwise_reverse]
    exact hseen_pw.imp (fun h => by rw [hK.symm]; exact h)
  | cons u rest ih =>
    unfold dedupParentsAux
    by_cases hany : seen.any (fun v => (K u v).val == 0) = true
    · simp only [hany, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := ih seen hseen_pw
      refine ⟨h1, ?_, h3⟩
      intro w hw
      rcases List.mem_cons.mp hw with hwu | hrest
      · subst hwu
        rw [List.any_eq_true] at hany
        rcases hany with ⟨v, hv, h0⟩
        have h0' : (K w v).val = 0 := beq_iff_eq.mp h0
        rcases h1 v hv with ⟨v', hv', hv0⟩
        refine ⟨v', hv', ?_⟩
        have ht := hK.tri w v v'
        omega
      · exact h2 w hrest
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hpw' : (u :: seen).Pairwise (fun a b => 0 < (K a b).val) := by
        rw [List.pairwise_cons]
        refine ⟨?_, hseen_pw⟩
        intro v hv
        have hne : (K u v).val ≠ 0 := by
          intro h0
          apply hany
          exact List.any_eq_true.mpr ⟨v, hv, beq_iff_eq.mpr h0⟩
        omega
      have ⟨h1, h2, h3⟩ := ih (u :: seen) hpw'
      refine ⟨fun w hw => h1 w (List.mem_cons_of_mem u hw), ?_, h3⟩
      intro w hw
      rcases List.mem_cons.mp hw with hwu | hrest
      · subst hwu; exact h1 w (List.mem_cons_self ..)
      · exact h2 w hrest

private lemma dedupParents_rep {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {B : List (Fin n)} {u : Fin n} (hu : u ∈ B) :
    ∃ u' ∈ dedupParents K B, (K u u').val = 0 :=
  (dedupParentsAux_inv hK [] B List.Pairwise.nil).2.1 u hu

private lemma dedupParents_nodup {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    (B : List (Fin n)) : (dedupParents K B).Nodup := by
  have hpw := (dedupParentsAux_inv hK [] B List.Pairwise.nil).2.2
  exact hpw.imp (fun h hEq => by subst hEq; rw [hK.diag] at h; exact Nat.lt_irrefl 0 h)

private lemma two_le_length_of_mem_ne {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne
    | cons y ys => simp

private lemma three_le_length_of_mem_ne {α : Type*} {l : List α} {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ l.length := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
        rcases ha with hax | hay <;> rcases hb with hbx | hby <;> rcases hc with hcx | hcy
        · exact absurd (hax.trans hbx.symm) hab
        · exact absurd (hax.trans hbx.symm) hab
        · exact absurd (hax.trans hcx.symm) hac
        · exact absurd (hby.trans hcy.symm) hbc
        · exact absurd (hbx.trans hcx.symm) hbc
        · exact absurd (hay.trans hcy.symm) hac
        · exact absurd (hay.trans hby.symm) hab
        · exact absurd (hay.trans hby.symm) hab
      | cons z zs => simp

private lemma stepCost_le_6 {n : Nat} (K : Fin n → Fin n → Fin 4) (x : Fin n) (B : List (Fin n)) :
    stepCost K x B ≤ 6 := by
  unfold stepCost
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · split
        · omega
        · split <;> omega
      · split <;> omega

private lemma stepCost_eq_0 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {u : Fin n}
    (hu : u ∈ B) (h0 : (K x u).val = 0) : stepCost K x B = 0 := by
  rcases dedupParents_rep hK hu with ⟨u', hu', hu0⟩
  have hx0 : (K x u').val = 0 := by
    rw [← metric_eq_of_zero hK hu0 x]; exact h0
  unfold stepCost
  dsimp only
  have hany : (dedupParents K B).any (fun w => (K x w).val == 0) = true :=
    List.any_eq_true.mpr ⟨u', hu', beq_iff_eq.mpr hx0⟩
  simp [hany]

private lemma stepCost_le_3_of_le1 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {y : Fin n}
    (hy : y ∈ B) (hle1 : (K x y).val ≤ 1) : stepCost K x B ≤ 3 := by
  by_cases h0 : (K x y).val = 0
  · rw [stepCost_eq_0 hK hy h0]; decide
  · have h1 : (K x y).val = 1 := by omega
    rcases dedupParents_rep hK hy with ⟨y', hy', hy0⟩
    have hxy' : (K x y').val = 1 := by
      rw [← metric_eq_of_zero hK hy0 x]; exact h1
    unfold stepCost
    dsimp only
    split
    · omega
    · split
      · omega
      · rename_i htight
        have hmem : y' ∈ (dedupParents K B).filter (fun w => (K x w).val == 1) :=
          List.mem_filter.mpr ⟨hy', beq_iff_eq.mpr hxy'⟩
        cases htf : (dedupParents K B).filter (fun w => (K x w).val == 1) with
        | nil => rw [htf] at hmem; simp at hmem
        | cons z zs =>
          dsimp only
          split
          · omega
          · split <;> omega

private lemma stepCost_le_1_of_two_le1 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {u v : Fin n}
    (hu : u ∈ B) (hv : v ∈ B)
    (hu1 : (K x u).val ≤ 1) (hv1 : (K x v).val ≤ 1) (hpos : 0 < (K u v).val) :
    stepCost K x B ≤ 1 := by
  by_cases hu0 : (K x u).val = 0
  · rw [stepCost_eq_0 hK hu hu0]; decide
  by_cases hv0 : (K x v).val = 0
  · rw [stepCost_eq_0 hK hv hv0]; decide
  rcases dedupParents_rep hK hu with ⟨u', hu', hu0'⟩
  rcases dedupParents_rep hK hv with ⟨v', hv', hv0'⟩
  have hxu' : (K x u').val = 1 := by rw [← metric_eq_of_zero hK hu0' x]; omega
  have hxv' : (K x v').val = 1 := by rw [← metric_eq_of_zero hK hv0' x]; omega
  have hne : u' ≠ v' := by
    intro hEq
    subst hEq
    have h1 := metric_eq_of_zero hK hv0' u
    rw [metric_eq_of_zero_left hK hu0' u', hK.diag] at h1
    omega
  unfold stepCost
  dsimp only
  split
  · omega
  · have hmemu : u' ∈ (dedupParents K B).filter (fun w => (K x w).val == 1) :=
      List.mem_filter.mpr ⟨hu', beq_iff_eq.mpr hxu'⟩
    have hmemv : v' ∈ (dedupParents K B).filter (fun w => (K x w).val == 1) :=
      List.mem_filter.mpr ⟨hv', beq_iff_eq.mpr hxv'⟩
    have hlen : 2 ≤ ((dedupParents K B).filter (fun w => (K x w).val == 1)).length :=
      two_le_length_of_mem_ne hmemu hmemv hne
    simp [hlen]

private lemma stepCost_le_2_of_le1_le2 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {y u : Fin n}
    (hy : y ∈ B) (hu : u ∈ B)
    (hy1 : (K x y).val ≤ 1) (hu2 : (K x u).val ≤ 2) (hyu : 2 ≤ (K y u).val) :
    stepCost K x B ≤ 2 := by
  by_cases hy0 : (K x y).val = 0
  · rw [stepCost_eq_0 hK hy hy0]; decide
  by_cases hu1 : (K x u).val ≤ 1
  · exact Nat.le_trans (stepCost_le_1_of_two_le1 hK hy hu hy1 hu1 (by omega)) (by decide)
  have hy_eq : (K x y).val = 1 := by omega
  have hu_eq : (K x u).val = 2 := by omega
  rcases dedupParents_rep hK hy with ⟨y', hy', hy0'⟩
  rcases dedupParents_rep hK hu with ⟨u', hu', hu0'⟩
  have hxy' : (K x y').val = 1 := by rw [← metric_eq_of_zero hK hy0' x]; exact hy_eq
  have hxu' : (K x u').val = 2 := by rw [← metric_eq_of_zero hK hu0' x]; exact hu_eq
  have hyu' : 2 ≤ (K y' u').val := by
    rw [← metric_eq_of_zero hK hu0' y', ← metric_eq_of_zero_left hK hy0' u]; exact hyu
  unfold stepCost
  dsimp only
  split
  · omega
  · split
    · omega
    · rename_i hnot2
      have hmemy : y' ∈ (dedupParents K B).filter (fun w => (K x w).val == 1) :=
        List.mem_filter.mpr ⟨hy', beq_iff_eq.mpr hxy'⟩
      have hmemu : u' ∈ (dedupParents K B).filter (fun w => (K x w).val == 2) :=
        List.mem_filter.mpr ⟨hu', beq_iff_eq.mpr hxu'⟩
      cases htf : (dedupParents K B).filter (fun w => (K x w).val == 1) with
      | nil => rw [htf] at hmemy; simp at hmemy
      | cons z zs =>
        have hzs : zs = [] := by
          cases zs with
          | nil => rfl
          | cons _ _ =>
            have : 2 ≤ ((dedupParents K B).filter (fun w => (K x w).val == 1)).length := by
              rw [htf]; simp
            exact absurd this hnot2
        subst hzs
        rw [htf] at hmemy
        have hzy : y' = z := List.mem_singleton.mp hmemy
        subst hzy
        dsimp only
        have hrel : u' ∈ ((dedupParents K B).filter (fun w => (K x w).val == 2)).filter
            (fun w => 2 ≤ (K y' w).val) :=
          List.mem_filter.mpr ⟨hmemu, decide_eq_true hyu'⟩
        have hne_empty :
            (!(((dedupParents K B).filter (fun w => (K x w).val == 2)).filter
              (fun w => 2 ≤ (K y' w).val)).isEmpty) = true := by
          cases hrl : ((dedupParents K B).filter (fun w => (K x w).val == 2)).filter
              (fun w => 2 ≤ (K y' w).val) with
          | nil => rw [hrl] at hrel; simp at hrel
          | cons _ _ => rfl
        split
        · omega
        · omega

private lemma stepCost_le_1_of_le1_two_le2 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {y u v : Fin n}
    (hy : y ∈ B) (hu : u ∈ B) (hv : v ∈ B)
    (hy1 : (K x y).val ≤ 1) (hu2 : (K x u).val ≤ 2) (hv2 : (K x v).val ≤ 2)
    (hyu : 2 ≤ (K y u).val) (hyv : 2 ≤ (K y v).val) (huv : 0 < (K u v).val)
    (h3 : (K y u).val = 3 ∨ (K y v).val = 3 ∨ (K u v).val = 3) :
    stepCost K x B ≤ 1 := by
  by_cases hy0 : (K x y).val = 0
  · rw [stepCost_eq_0 hK hy hy0]; decide
  by_cases hu1 : (K x u).val ≤ 1
  · exact stepCost_le_1_of_two_le1 hK hy hu hy1 hu1 (by omega)
  by_cases hv1 : (K x v).val ≤ 1
  · exact stepCost_le_1_of_two_le1 hK hy hv hy1 hv1 (by omega)
  rcases dedupParents_rep hK hy with ⟨y', hy', hy0'⟩
  rcases dedupParents_rep hK hu with ⟨u', hu', hu0'⟩
  rcases dedupParents_rep hK hv with ⟨v', hv', hv0'⟩
  have hxy' : (K x y').val = 1 := by rw [← metric_eq_of_zero hK hy0' x]; omega
  have hxu' : (K x u').val = 2 := by rw [← metric_eq_of_zero hK hu0' x]; omega
  have hxv' : (K x v').val = 2 := by rw [← metric_eq_of_zero hK hv0' x]; omega
  have heq_yu : K y' u' = K y u := by
    rw [← metric_eq_of_zero hK hu0' y', ← metric_eq_of_zero_left hK hy0' u]
  have heq_yv : K y' v' = K y v := by
    rw [← metric_eq_of_zero hK hv0' y', ← metric_eq_of_zero_left hK hy0' v]
  have heq_uv : K u' v' = K u v := by
    rw [← metric_eq_of_zero hK hv0' u', ← metric_eq_of_zero_left hK hu0' v]
  have hne : u' ≠ v' := by
    intro hEq; subst hEq; rw [hK.diag] at heq_uv; omega
  unfold stepCost
  dsimp only
  split
  · omega
  · split
    · omega
    · rename_i hnot2
      have hmemy : y' ∈ (dedupParents K B).filter (fun w => (K x w).val == 1) :=
        List.mem_filter.mpr ⟨hy', beq_iff_eq.mpr hxy'⟩
      have hmemu : u' ∈ (dedupParents K B).filter (fun w => (K x w).val == 2) :=
        List.mem_filter.mpr ⟨hu', beq_iff_eq.mpr hxu'⟩
      have hmemv : v' ∈ (dedupParents K B).filter (fun w => (K x w).val == 2) :=
        List.mem_filter.mpr ⟨hv', beq_iff_eq.mpr hxv'⟩
      cases htf : (dedupParents K B).filter (fun w => (K x w).val == 1) with
      | nil => rw [htf] at hmemy; simp at hmemy
      | cons z zs =>
        have hzs : zs = [] := by
          cases zs with
          | nil => rfl
          | cons _ _ =>
            have : 2 ≤ ((dedupParents K B).filter (fun w => (K x w).val == 1)).length := by
              rw [htf]; simp
            exact absurd this hnot2
        subst hzs
        rw [htf] at hmemy
        have hzy : y' = z := List.mem_singleton.mp hmemy
        subst hzy
        dsimp only
        have hrelu : u' ∈ ((dedupParents K B).filter (fun w => (K x w).val == 2)).filter
            (fun w => 2 ≤ (K y' w).val) :=
          List.mem_filter.mpr ⟨hmemu, decide_eq_true (by rw [heq_yu]; exact hyu)⟩
        have hrelv : v' ∈ ((dedupParents K B).filter (fun w => (K x w).val == 2)).filter
            (fun w => 2 ≤ (K y' w).val) :=
          List.mem_filter.mpr ⟨hmemv, decide_eq_true (by rw [heq_yv]; exact hyv)⟩
        have hany : (((dedupParents K B).filter (fun w => (K x w).val == 2)).filter
            (fun w => 2 ≤ (K y' w).val)).any (fun a =>
              (((dedupParents K B).filter (fun w => (K x w).val == 2)).filter
                (fun w => 2 ≤ (K y' w).val)).any (fun b =>
                  a != b &&
                    ((K y' a).val == 3 || (K y' b).val == 3 || (K a b).val == 3))) = true := by
          refine List.any_eq_true.mpr ⟨u', hrelu, List.any_eq_true.mpr ⟨v', hrelv, ?_⟩⟩
          rw [Bool.and_eq_true, bne_iff_ne, heq_yu, heq_yv, heq_uv]
          refine ⟨hne, ?_⟩
          rcases h3 with h3a | h3b | h3c
          · simp [h3a]
          · simp [h3b]
          · simp [h3c]
        simp only [hany, ↓reduceIte]
        exact Nat.le_refl 1

private lemma stepCost_le_5_of_le2 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {u : Fin n}
    (hu : u ∈ B) (hu2 : (K x u).val ≤ 2) : stepCost K x B ≤ 5 := by
  by_cases hu1 : (K x u).val ≤ 1
  · exact Nat.le_trans (stepCost_le_3_of_le1 hK hu hu1) (by decide)
  rcases dedupParents_rep hK hu with ⟨u', hu', hu0'⟩
  have hxu' : (K x u').val = 2 := by rw [← metric_eq_of_zero hK hu0' x]; omega
  unfold stepCost
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · split
        · omega
        · split <;> omega
      · split
        · omega
        · have hmem : u' ∈ (dedupParents K B).filter (fun w => (K x w).val == 2) :=
            List.mem_filter.mpr ⟨hu', beq_iff_eq.mpr hxu'⟩
          have hpos : 1 ≤ ((dedupParents K B).filter (fun w => (K x w).val == 2)).length :=
            List.length_pos_of_mem hmem
          omega

private lemma stepCost_le_4_of_two_le2 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {u v : Fin n}
    (hu : u ∈ B) (hv : v ∈ B)
    (hu2 : (K x u).val ≤ 2) (hv2 : (K x v).val ≤ 2) (huv : 0 < (K u v).val) :
    stepCost K x B ≤ 4 := by
  by_cases hu1 : (K x u).val ≤ 1
  · exact Nat.le_trans (stepCost_le_3_of_le1 hK hu hu1) (by decide)
  by_cases hv1 : (K x v).val ≤ 1
  · exact Nat.le_trans (stepCost_le_3_of_le1 hK hv hv1) (by decide)
  rcases dedupParents_rep hK hu with ⟨u', hu', hu0'⟩
  rcases dedupParents_rep hK hv with ⟨v', hv', hv0'⟩
  have hxu' : (K x u').val = 2 := by rw [← metric_eq_of_zero hK hu0' x]; omega
  have hxv' : (K x v').val = 2 := by rw [← metric_eq_of_zero hK hv0' x]; omega
  have heq_uv : K u' v' = K u v := by
    rw [← metric_eq_of_zero hK hv0' u', ← metric_eq_of_zero_left hK hu0' v]
  have hne : u' ≠ v' := by
    intro hEq; subst hEq; rw [hK.diag] at heq_uv; omega
  unfold stepCost
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · split
        · omega
        · split <;> omega
      · split
        · omega
        · have hmemu : u' ∈ (dedupParents K B).filter (fun w => (K x w).val == 2) :=
            List.mem_filter.mpr ⟨hu', beq_iff_eq.mpr hxu'⟩
          have hmemv : v' ∈ (dedupParents K B).filter (fun w => (K x w).val == 2) :=
            List.mem_filter.mpr ⟨hv', beq_iff_eq.mpr hxv'⟩
          have hlen : 2 ≤ ((dedupParents K B).filter (fun w => (K x w).val == 2)).length :=
            two_le_length_of_mem_ne hmemu hmemv hne
          omega

private lemma stepCost_le_3_of_three_le2 {n : Nat} {K : Fin n → Fin n → Fin 4} (hK : IsMetric K)
    {x : Fin n} {B : List (Fin n)} {u v w : Fin n}
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
    (hu2 : (K x u).val ≤ 2) (hv2 : (K x v).val ≤ 2) (hw2 : (K x w).val ≤ 2)
    (huv : 0 < (K u v).val) (huw : 0 < (K u w).val) (hvw : 0 < (K v w).val)
    (hge2 : 2 ≤ (K u v).val ∨ 2 ≤ (K u w).val ∨ 2 ≤ (K v w).val) :
    stepCost K x B ≤ 3 := by
  by_cases hu1 : (K x u).val ≤ 1
  · exact stepCost_le_3_of_le1 hK hu hu1
  by_cases hv1 : (K x v).val ≤ 1
  · exact stepCost_le_3_of_le1 hK hv hv1
  by_cases hw1 : (K x w).val ≤ 1
  · exact stepCost_le_3_of_le1 hK hw hw1
  rcases dedupParents_rep hK hu with ⟨u', hu', hu0'⟩
  rcases dedupParents_rep hK hv with ⟨v', hv', hv0'⟩
  rcases dedupParents_rep hK hw with ⟨w', hw', hw0'⟩
  have hxu' : (K x u').val = 2 := by rw [← metric_eq_of_zero hK hu0' x]; omega
  have hxv' : (K x v').val = 2 := by rw [← metric_eq_of_zero hK hv0' x]; omega
  have hxw' : (K x w').val = 2 := by rw [← metric_eq_of_zero hK hw0' x]; omega
  have heq_uv : K u' v' = K u v := by
    rw [← metric_eq_of_zero hK hv0' u', ← metric_eq_of_zero_left hK hu0' v]
  have heq_uw : K u' w' = K u w := by
    rw [← metric_eq_of_zero hK hw0' u', ← metric_eq_of_zero_left hK hu0' w]
  have heq_vw : K v' w' = K v w := by
    rw [← metric_eq_of_zero hK hw0' v', ← metric_eq_of_zero_left hK hv0' w]
  have hne_uv : u' ≠ v' := by intro hEq; subst hEq; rw [hK.diag] at heq_uv; omega
  have hne_uw : u' ≠ w' := by intro hEq; subst hEq; rw [hK.diag] at heq_uw; omega
  have hne_vw : v' ≠ w' := by intro hEq; subst hEq; rw [hK.diag] at heq_vw; omega
  unfold stepCost
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · split
        · omega
        · split <;> omega
      · have hmemu : u' ∈ (dedupParents K B).filter (fun z => (K x z).val == 2) :=
          List.mem_filter.mpr ⟨hu', beq_iff_eq.mpr hxu'⟩
        have hmemv : v' ∈ (dedupParents K B).filter (fun z => (K x z).val == 2) :=
          List.mem_filter.mpr ⟨hv', beq_iff_eq.mpr hxv'⟩
        have hmemw : w' ∈ (dedupParents K B).filter (fun z => (K x z).val == 2) :=
          List.mem_filter.mpr ⟨hw', beq_iff_eq.mpr hxw'⟩
        have hlen : 3 ≤ ((dedupParents K B).filter (fun z => (K x z).val == 2)).length :=
          three_le_length_of_mem_ne hmemu hmemv hmemw hne_uv hne_uw hne_vw
        have hany : ((dedupParents K B).filter (fun z => (K x z).val == 2)).any (fun a =>
            ((dedupParents K B).filter (fun z => (K x z).val == 2)).any
              (fun b => decide (2 ≤ (K a b).val))) = true := by
          rcases hge2 with h1 | h2 | h3
          · exact List.any_eq_true.mpr ⟨u', hmemu,
              List.any_eq_true.mpr ⟨v', hmemv, decide_eq_true (by rw [heq_uv]; exact h1)⟩⟩
          · exact List.any_eq_true.mpr ⟨u', hmemu,
              List.any_eq_true.mpr ⟨w', hmemw, decide_eq_true (by rw [heq_uw]; exact h2)⟩⟩
          · exact List.any_eq_true.mpr ⟨v', hmemv,
              List.any_eq_true.mpr ⟨w', hmemw, decide_eq_true (by rw [heq_vw]; exact h3)⟩⟩
        have hboth :
            (decide (3 ≤ ((dedupParents K B).filter (fun z => (K x z).val == 2)).length) &&
              ((dedupParents K B).filter (fun z => (K x z).val == 2)).any (fun a =>
                ((dedupParents K B).filter (fun z => (K x z).val == 2)).any
                  (fun b => decide (2 ≤ (K a b).val)))) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlen, hany⟩
        simp only [hboth, ↓reduceIte]
        exact Nat.le_refl 3

/-! ### Mask predicates and witness rule checking -/

private def maskIsZero (m : Nat) : Bool := m == 1
private def maskLe1 (m : Nat) : Bool := (m &&& 12) == 0
private def maskLe2 (m : Nat) : Bool := (m &&& 8) == 0
private def maskPos (m : Nat) : Bool := (m &&& 1) == 0
private def maskGe2 (m : Nat) : Bool := (m &&& 3) == 0
private def maskIsThree (m : Nat) : Bool := m == 8

private lemma val_eq_0_of_maskIsZero {m : Nat} {v : Fin 4}
    (hm : maskIsZero m = true) (hv : m.testBit v.val = true) : v.val = 0 := by
  have heq : m = 1 := beq_iff_eq.mp hm
  subst heq
  fin_cases v <;> first | rfl | exact absurd hv (by decide)

private lemma val_le_1_of_maskLe1 {m : Nat} {v : Fin 4}
    (hm : maskLe1 m = true) (hv : m.testBit v.val = true) : v.val ≤ 1 := by
  have h0 : (m &&& 12) = 0 := beq_iff_eq.mp hm
  fin_cases v
  · decide
  · decide
  · exfalso
    have := land_ne_zero_of_testBit hv (by decide : (12 : Nat).testBit 2 = true)
    simp [h0] at this
  · exfalso
    have := land_ne_zero_of_testBit hv (by decide : (12 : Nat).testBit 3 = true)
    simp [h0] at this

private lemma val_le_2_of_maskLe2 {m : Nat} {v : Fin 4}
    (hm : maskLe2 m = true) (hv : m.testBit v.val = true) : v.val ≤ 2 := by
  have h0 : (m &&& 8) = 0 := beq_iff_eq.mp hm
  fin_cases v
  · decide
  · decide
  · decide
  · exfalso
    have := land_ne_zero_of_testBit hv (by decide : (8 : Nat).testBit 3 = true)
    simp [h0] at this

private lemma val_pos_of_maskPos {m : Nat} {v : Fin 4}
    (hm : maskPos m = true) (hv : m.testBit v.val = true) : 0 < v.val := by
  have h0 : (m &&& 1) = 0 := beq_iff_eq.mp hm
  fin_cases v
  · exfalso
    have := land_ne_zero_of_testBit hv (by decide : (1 : Nat).testBit 0 = true)
    simp [h0] at this
  · decide
  · decide
  · decide

private lemma val_ge_2_of_maskGe2 {m : Nat} {v : Fin 4}
    (hm : maskGe2 m = true) (hv : m.testBit v.val = true) : 2 ≤ v.val := by
  have h0 : (m &&& 3) = 0 := beq_iff_eq.mp hm
  fin_cases v
  · exfalso
    have := land_ne_zero_of_testBit hv (by decide : (3 : Nat).testBit 0 = true)
    simp [h0] at this
  · exfalso
    have := land_ne_zero_of_testBit hv (by decide : (3 : Nat).testBit 1 = true)
    simp [h0] at this
  · decide
  · decide

private lemma val_eq_3_of_maskIsThree {m : Nat} {v : Fin 4}
    (hm : maskIsThree m = true) (hv : m.testBit v.val = true) : v.val = 3 := by
  have heq : m = 8 := beq_iff_eq.mp hm
  subst heq
  fin_cases v <;> first | rfl | exact absurd hv (by decide)

/-- Extract the `t`-th vertex (`0..n-1`) from a 3-bit-packed ordering `ord`. -/
def ordAt (ord t : Nat) : Nat :=
  (ord >>> (3 * t)) &&& 7

/-- Verify that `ord` encodes a bijection `Fin n → Fin n`. -/
def checkOrdPerm (n ord : Nat) : Bool :=
  (List.range n).all (fun t => ordAt ord t < n) &&
  (List.range n).all (fun a => (List.range n).any (fun t => ordAt ord t == a))

/-- Helper checking a decoded step rule `(tag, p1, p2, p3)` at step `t`. -/
def evalStepRuleAux (masks ord t tag p1 p2 p3 : Nat) : Option Nat :=
  let x := ordAt ord t
  let u1 := ordAt ord p1
  let u2 := ordAt ord p2
  let u3 := ordAt ord p3
  match tag with
  | 0 =>
    if p1 < t && maskIsZero (getMask masks x u1) then some 0 else none
  | 1 =>
    if p1 < t && p2 < t && p1 != p2 &&
       maskLe1 (getMask masks x u1) && maskLe1 (getMask masks x u2) &&
       maskPos (getMask masks u1 u2) then some 1 else none
  | 2 =>
    if p1 < t && p2 < t && p3 < t && p1 != p2 && p1 != p3 && p2 != p3 &&
       maskLe1 (getMask masks x u1) && maskLe2 (getMask masks x u2) &&
       maskLe2 (getMask masks x u3) && maskGe2 (getMask masks u1 u2) &&
       maskGe2 (getMask masks u1 u3) && maskPos (getMask masks u2 u3) &&
       (maskIsThree (getMask masks u1 u2) || maskIsThree (getMask masks u1 u3) ||
        maskIsThree (getMask masks u2 u3)) then some 1 else none
  | 3 =>
    if p1 < t && p2 < t && p1 != p2 &&
       maskLe1 (getMask masks x u1) && maskLe2 (getMask masks x u2) &&
       maskGe2 (getMask masks u1 u2) then some 2 else none
  | 4 =>
    if p1 < t && maskLe1 (getMask masks x u1) then some 3 else none
  | 5 =>
    if p1 < t && p2 < t && p3 < t && p1 != p2 && p1 != p3 && p2 != p3 &&
       maskLe2 (getMask masks x u1) && maskLe2 (getMask masks x u2) &&
       maskLe2 (getMask masks x u3) && maskPos (getMask masks u1 u2) &&
       maskPos (getMask masks u1 u3) && maskPos (getMask masks u2 u3) &&
       (maskGe2 (getMask masks u1 u2) || maskGe2 (getMask masks u1 u3) ||
        maskGe2 (getMask masks u2 u3)) then some 3 else none
  | 6 =>
    if p1 < t && p2 < t && p1 != p2 &&
       maskLe2 (getMask masks x u1) && maskLe2 (getMask masks x u2) &&
       maskPos (getMask masks u1 u2) then some 4 else none
  | 7 =>
    if p1 < t && maskLe2 (getMask masks x u1) then some 5 else none
  | 8 => some 6
  | _ => none

/-- Check a single step rule packed in 16 bits at step `t` (`1 ≤ t < n`).
Returns `some cost` if valid, `none` otherwise. -/
def evalStepRule (masks ord t step : Nat) : Option Nat :=
  evalStepRuleAux masks ord t
    (step &&& 15) ((step >>> 4) &&& 7) ((step >>> 7) &&& 7) ((step >>> 10) &&& 7)

/-- Sum the verified step costs for steps `t = 1..n-1`. -/
def evalOrderRules (n masks ord rul : Nat) : Option Nat :=
  (List.range n).foldl
    (fun acc t =>
      match acc with
      | none => none
      | some tot =>
        if t == 0 then some tot
        else
          let step := (rul >>> (16 * (t - 1))) &&& 65535
          match evalStepRule masks ord t step with
          | none => none
          | some c => some (tot + c))
    (some 0)

/-- Verify a permutation leaf witness `W ord rul`. -/
def checkPermLeaf (n WPack masks ord rul : Nat) : Bool :=
  if checkOrdPerm n ord then
    match evalOrderRules n masks ord rul with
    | none => false
    | some tot => decide (2 * tot < wLB n WPack masks)
  else false

/-- Verify that every rank matrix in `masks` is principal. -/
def checkPrincLeaf (n cPack : Nat) (canPrinc : Bool) (masks : Nat) : Bool :=
  canPrinc &&
  (List.range n).all (fun j =>
    (List.range j).all (fun i =>
      let bi := if cPack.testBit i then 1 else 0
      let bj := if cPack.testBit j then 1 else 0
      getMask masks i j == (1 <<< (bi + bj))))

/-- Verify that every rank matrix in `masks` is an exceptional octahedral profile. -/
def checkExcepLeaf (n WPack cPack : Nat) (isExcepPair : Bool) (masks : Nat) : Bool :=
  isExcepPair && (n == 6) && (cPack &&& 63 == 0) &&
  (wLB 6 WPack masks == 38) &&
  (List.range 6).all (fun j =>
    (List.range j).all (fun i =>
      let m := getMask masks i j
      if getW WPack i j > 0 then m == 4 else m == 8)) &&
  (List.range 6).all (fun i =>
    let deg2 := ((List.range 6).filter (fun j => j != i && getMask masks i j == 4)).length
    let deg3 := ((List.range 6).filter (fun j => j != i && getMask masks i j == 8)).length
    deg2 == 4 && deg3 == 1)

/-- Branch-and-bound proof certificate for one canonical weighted-cut problem. -/
inductive Cert where
  | P : Cert
  | E : Cert
  | U (a b c : Nat) : Cert
  | N (a b c : Nat) (next : Cert) : Cert
  | S (idx m1 m2 : Nat) (c1 c2 : Cert) : Cert
  | W (ord rul : Nat) : Cert

/-- Structural checker for a `Cert` tree. -/
def checkCert (n WPack cPack : Nat) (canPrinc isExcepPair : Bool)
    (masks : Nat) : Cert → Bool
  | .P => checkPrincLeaf n cPack canPrinc masks
  | .E => checkExcepLeaf n WPack cPack isExcepPair masks
  | .U a b c =>
    decide (a < b) && decide (b < c) && decide (c < n) &&
    ((getMask masks a b &&& triReach (getMask masks a c) (getMask masks b c)) == 0)
  | .N a b c next =>
    decide (a < b) && decide (b < c) && decide (c < n) &&
    checkCert n WPack cPack canPrinc isExcepPair (narrowTriple masks a b c) next
  | .S idx m1 m2 c1 c2 =>
    let old := (masks >>> (4 * idx)) &&& 15
    ((old &&& (m1 ||| m2)) == old) &&
    checkCert n WPack cPack canPrinc isExcepPair (setMaskIdx masks idx (old &&& m1)) c1 &&
    checkCert n WPack cPack canPrinc isExcepPair (setMaskIdx masks idx (old &&& m2)) c2
  | .W ord rul => checkPermLeaf n WPack masks ord rul

/-! ### Soundness of `checkPermLeaf`, `checkPrincLeaf`, `checkExcepLeaf`, and `checkCert` -/

private lemma permOfOrd {n ord : Nat} (hperm : checkOrdPerm n ord = true) :
    ∃ π : Equiv.Perm (Fin n), ∀ t : Fin n, (π t).val = ordAt ord t.val := by
  unfold checkOrdPerm at hperm
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hperm
  have hlt : ∀ t : Fin n, ordAt ord t.val < n := fun t =>
    of_decide_eq_true (hperm.1 t.val (List.mem_range.mpr t.isLt))
  let f : Fin n → Fin n := fun t => ⟨ordAt ord t.val, hlt t⟩
  have hsurj : Function.Surjective f := by
    intro a
    have ha := hperm.2 a.val (List.mem_range.mpr a.isLt)
    rw [List.any_eq_true] at ha
    rcases ha with ⟨t, ht, heq⟩
    exact ⟨⟨t, List.mem_range.mp ht⟩, Fin.ext (beq_iff_eq.mp heq)⟩
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl⟩

private lemma evalStepRuleAux_sound {n masks ord : Nat} {K : Fin n → Fin n → Fin 4}
    (hK : IsMetric K) (hmatch : MasksMatch masks K)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ s : Fin n, (π s).val = ordAt ord s.val)
    {t : Fin n} (tag p1 p2 p3 c : Nat)
    (heval : evalStepRuleAux masks ord t.val tag p1 p2 p3 = some c) :
    stepCost K (π t) (((List.finRange n).filter (fun s => s.val < t.val)).map π) ≤ c := by
  let B := ((List.finRange n).filter (fun s => s.val < t.val)).map π
  have hmemB : ∀ {p : Nat} (hp : p < t.val),
      π ⟨p, Nat.lt_trans hp t.isLt⟩ ∈ B := by
    intro p hp
    exact List.mem_map.mpr ⟨⟨p, Nat.lt_trans hp t.isLt⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hp⟩, rfl⟩
  have hget : ∀ {p q : Nat} (hp : p < n) (hq : q < n), p ≠ q →
      (getMask masks (ordAt ord p) (ordAt ord q)).testBit
        (K (π ⟨p, hp⟩) (π ⟨q, hq⟩)).val = true := by
    intro p q hp hq hne
    have h1 : (π ⟨p, hp⟩).val = ordAt ord p := hπ ⟨p, hp⟩
    have h2 : (π ⟨q, hq⟩).val = ordAt ord q := hπ ⟨q, hq⟩
    rw [← h1, ← h2]
    exact hmatch.testBit_symm hK.symm (fun h => hne (congrArg Fin.val (π.injective h)))
  have hgett : ∀ {p : Nat} (hp : p < t.val),
      (getMask masks (ordAt ord t.val) (ordAt ord p)).testBit
        (K (π t) (π ⟨p, Nat.lt_trans hp t.isLt⟩)).val = true := by
    intro p hp
    exact hget t.isLt (Nat.lt_trans hp t.isLt) (Nat.ne_of_gt hp)
  match tag, heval with
  | 0, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have h0 := val_eq_0_of_maskIsZero hcond.2 (hgett hcond.1)
      rw [stepCost_eq_0 hK (hmemB hcond.1) h0]
    · simp at heval
  | 1, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hp1, hp2⟩, h12⟩, hm1⟩, hm2⟩, hm12⟩
      exact stepCost_le_1_of_two_le1 hK (hmemB hp1) (hmemB hp2)
        (val_le_1_of_maskLe1 hm1 (hgett hp1))
        (val_le_1_of_maskLe1 hm2 (hgett hp2))
        (val_pos_of_maskPos hm12 (hget (Nat.lt_trans hp1 t.isLt) (Nat.lt_trans hp2 t.isLt) h12))
    · simp at heval
  | 2, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, h12⟩, h13⟩, h23⟩,
        hm1⟩, hm2⟩, hm3⟩, hge12⟩, hge13⟩, hpos23⟩, h3⟩
      have h1lt := Nat.lt_trans hp1 t.isLt
      have h2lt := Nat.lt_trans hp2 t.isLt
      have h3lt := Nat.lt_trans hp3 t.isLt
      have h3' :
          (K (π ⟨p1, h1lt⟩) (π ⟨p2, h2lt⟩)).val = 3 ∨
          (K (π ⟨p1, h1lt⟩) (π ⟨p3, h3lt⟩)).val = 3 ∨
          (K (π ⟨p2, h2lt⟩) (π ⟨p3, h3lt⟩)).val = 3 := by
        rcases h3 with (h3a | h3b) | h3c
        · exact Or.inl (val_eq_3_of_maskIsThree h3a (hget h1lt h2lt h12))
        · exact Or.inr (Or.inl (val_eq_3_of_maskIsThree h3b (hget h1lt h3lt h13)))
        · exact Or.inr (Or.inr (val_eq_3_of_maskIsThree h3c (hget h2lt h3lt h23)))
      exact stepCost_le_1_of_le1_two_le2 hK (hmemB hp1) (hmemB hp2) (hmemB hp3)
        (val_le_1_of_maskLe1 hm1 (hgett hp1))
        (val_le_2_of_maskLe2 hm2 (hgett hp2))
        (val_le_2_of_maskLe2 hm3 (hgett hp3))
        (val_ge_2_of_maskGe2 hge12 (hget h1lt h2lt h12))
        (val_ge_2_of_maskGe2 hge13 (hget h1lt h3lt h13))
        (val_pos_of_maskPos hpos23 (hget h2lt h3lt h23))
        h3'
    · simp at heval
  | 3, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hp1, hp2⟩, h12⟩, hm1⟩, hm2⟩, hge12⟩
      exact stepCost_le_2_of_le1_le2 hK (hmemB hp1) (hmemB hp2)
        (val_le_1_of_maskLe1 hm1 (hgett hp1))
        (val_le_2_of_maskLe2 hm2 (hgett hp2))
        (val_ge_2_of_maskGe2 hge12 (hget (Nat.lt_trans hp1 t.isLt) (Nat.lt_trans hp2 t.isLt) h12))
    · simp at heval
  | 4, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact stepCost_le_3_of_le1 hK (hmemB hcond.1) (val_le_1_of_maskLe1 hcond.2 (hgett hcond.1))
    · simp at heval
  | 5, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, h12⟩, h13⟩, h23⟩,
        hm1⟩, hm2⟩, hm3⟩, hpos12⟩, hpos13⟩, hpos23⟩, hge⟩
      have h1lt := Nat.lt_trans hp1 t.isLt
      have h2lt := Nat.lt_trans hp2 t.isLt
      have h3lt := Nat.lt_trans hp3 t.isLt
      have hge' :
          2 ≤ (K (π ⟨p1, h1lt⟩) (π ⟨p2, h2lt⟩)).val ∨
          2 ≤ (K (π ⟨p1, h1lt⟩) (π ⟨p3, h3lt⟩)).val ∨
          2 ≤ (K (π ⟨p2, h2lt⟩) (π ⟨p3, h3lt⟩)).val := by
        rcases hge with (hga | hgb) | hgc
        · exact Or.inl (val_ge_2_of_maskGe2 hga (hget h1lt h2lt h12))
        · exact Or.inr (Or.inl (val_ge_2_of_maskGe2 hgb (hget h1lt h3lt h13)))
        · exact Or.inr (Or.inr (val_ge_2_of_maskGe2 hgc (hget h2lt h3lt h23)))
      exact stepCost_le_3_of_three_le2 hK (hmemB hp1) (hmemB hp2) (hmemB hp3)
        (val_le_2_of_maskLe2 hm1 (hgett hp1))
        (val_le_2_of_maskLe2 hm2 (hgett hp2))
        (val_le_2_of_maskLe2 hm3 (hgett hp3))
        (val_pos_of_maskPos hpos12 (hget h1lt h2lt h12))
        (val_pos_of_maskPos hpos13 (hget h1lt h3lt h13))
        (val_pos_of_maskPos hpos23 (hget h2lt h3lt h23))
        hge'
    · simp at heval
  | 6, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hp1, hp2⟩, h12⟩, hm1⟩, hm2⟩, hpos12⟩
      exact stepCost_le_4_of_two_le2 hK (hmemB hp1) (hmemB hp2)
        (val_le_2_of_maskLe2 hm1 (hgett hp1))
        (val_le_2_of_maskLe2 hm2 (hgett hp2))
        (val_pos_of_maskPos hpos12 (hget (Nat.lt_trans hp1 t.isLt) (Nat.lt_trans hp2 t.isLt) h12))
    · simp at heval
  | 7, heval =>
    simp only [evalStepRuleAux] at heval
    split at heval
    · rename_i hcond
      injection heval with hc; subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact stepCost_le_5_of_le2 hK (hmemB hcond.1) (val_le_2_of_maskLe2 hcond.2 (hgett hcond.1))
    · simp at heval
  | 8, heval =>
    simp only [evalStepRuleAux] at heval
    injection heval with hc; subst hc
    exact stepCost_le_6 K (π t) B
  | _ + 9, heval =>
    simp only [evalStepRuleAux] at heval; simp at heval

private lemma evalStepRule_sound {n masks ord : Nat} {K : Fin n → Fin n → Fin 4}
    (hK : IsMetric K) (hmatch : MasksMatch masks K)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ s : Fin n, (π s).val = ordAt ord s.val)
    {t : Fin n} (step c : Nat) (heval : evalStepRule masks ord t.val step = some c) :
    stepCost K (π t) (((List.finRange n).filter (fun s => s.val < t.val)).map π) ≤ c :=
  evalStepRuleAux_sound hK hmatch hπ _ _ _ _ c heval

private lemma evalOrderRules_aux {n masks ord rul : Nat} {K : Fin n → Fin n → Fin 4}
    (hK : IsMetric K) (hmatch : MasksMatch masks K)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ s : Fin n, (π s).val = ordAt ord s.val)
    (k : Nat) (hk : k ≤ n) (init tot : Nat)
    (heval :
      (List.range k).foldl
        (fun acc t =>
          match acc with
          | none => none
          | some s =>
            if t == 0 then some s
            else
              match evalStepRule masks ord t ((rul >>> (16 * (t - 1))) &&& 65535) with
              | none => none
              | some c => some (s + c))
        (some init) = some tot) :
    init + ∑ t : Fin k,
      (if t.val = 0 then 0
       else stepCost K (π ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩)
         (((List.finRange n).filter (fun s => s.val < t.val)).map π)) ≤ tot := by
  induction k generalizing tot with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at heval
    subst heval
    simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at heval
    cases hprev :
      (List.range m).foldl
        (fun acc t =>
          match acc with
          | none => none
          | some s =>
            if t == 0 then some s
            else
              match evalStepRule masks ord t ((rul >>> (16 * (t - 1))) &&& 65535) with
              | none => none
              | some c => some (s + c))
        (some init) with
    | none => rw [hprev] at heval; simp at heval
    | some prevTot =>
      rw [hprev] at heval
      dsimp only at heval
      have hih := ih (Nat.le_of_succ_le hk) prevTot hprev
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at heval
        subst heval
        simpa using hih
      · have hm0b : (m == 0) = false := beq_false_of_ne hm0
        rw [hm0b] at heval
        simp only [Bool.false_eq_true, ↓reduceIte] at heval
        cases hstep : evalStepRule masks ord m ((rul >>> (16 * (m - 1))) &&& 65535) with
        | none => rw [hstep] at heval; simp at heval
        | some c =>
          rw [hstep] at heval
          simp only [Option.some.injEq] at heval
          subst heval
          have hc := evalStepRule_sound hK hmatch hπ
            (t := ⟨m, hk⟩) ((rul >>> (16 * (m - 1))) &&& 65535) c hstep
          dsimp only at hc
          simp only [hm0, ↓reduceIte]
          omega

theorem checkPermLeaf_sound {n WPack masks ord rul : Nat}
    {W : Fin n → Fin n → Nat} {K : Fin n → Fin n → Fin 4}
    (hK : IsMetric K)
    (hW : ∀ i j : Fin n, i.val < j.val → W i j = getW WPack i.val j.val)
    (hmatch : MasksMatch masks K)
    (hchk : checkPermLeaf n WPack masks ord rul = true) :
    ∃ π : Equiv.Perm (Fin n),
      2 * orderCost K π <
        ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then W i j * (K i j).val else 0 := by
  unfold checkPermLeaf at hchk
  split at hchk
  · rename_i hperm
    cases heval : evalOrderRules n masks ord rul with
    | none => rw [heval] at hchk; simp at hchk
    | some tot =>
      rw [heval] at hchk
      have hlt : 2 * tot < wLB n WPack masks := of_decide_eq_true hchk
      rcases permOfOrd hperm with ⟨π, hπ⟩
      have hle := evalOrderRules_aux hK hmatch hπ n (Nat.le_refl n) 0 tot heval
      simp only [Nat.zero_add] at hle
      have hord : orderCost K π ≤ tot := by
        simpa [orderCost] using hle
      have hw := wLB_le_weight hW hmatch
      exact ⟨π, by omega⟩
  · simp at hchk

theorem checkPrincLeaf_sound {n cPack : Nat} {canPrinc : Bool} {masks : Nat}
    {b : Fin n → Bool} {K : Fin n → Fin n → Fin 4}
    (hK : IsMetric K) (hb : ∀ i : Fin n, b i = cPack.testBit i.val)
    (hmatch : MasksMatch masks K)
    (hchk : checkPrincLeaf n cPack canPrinc masks = true) :
    canPrinc = true ∧
      ∀ i j : Fin n, i ≠ j → (K i j).val = (if b i then 1 else 0) + (if b j then 1 else 0) := by
  unfold checkPrincLeaf at hchk
  rw [Bool.and_eq_true] at hchk
  refine ⟨hchk.1, ?_⟩
  have hall := List.all_eq_true.mp hchk.2
  have hlt_case : ∀ i j : Fin n, i.val < j.val →
      (K i j).val = (if b i then 1 else 0) + (if b j then 1 else 0) := by
    intro i j hij
    have hj := List.all_eq_true.mp (hall j.val (List.mem_range.mpr j.isLt)) i.val
      (List.mem_range.mpr hij)
    have hmeq : getMask masks i.val j.val =
        1 <<< ((if cPack.testBit i.val then 1 else 0) + (if cPack.testBit j.val then 1 else 0)) :=
      beq_iff_eq.mp hj
    have hbit := hmatch i j hij
    rw [hmeq, Nat.testBit_shiftLeft] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hsub0 : (K i j).val - ((if cPack.testBit i.val then 1 else 0) +
        (if cPack.testBit j.val then 1 else 0)) = 0 := by
      cases hd : (K i j).val - ((if cPack.testBit i.val then 1 else 0) +
          (if cPack.testBit j.val then 1 else 0)) with
      | zero => rfl
      | succ d => rw [hd, Nat.testBit_succ] at hbit; simp at hbit
    rw [hb i, hb j]
    omega
  intro i j hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hlt_case i j hlt
  · rw [hK.symm i j, hlt_case j i hgt, Nat.add_comm]

private lemma checkExcepLeaf_sound {n WPack cPack : Nat} {isExcepPair : Bool} {masks : Nat}
    {W : Fin n → Fin n → Nat} {b : Fin n → Bool} {K : Fin n → Fin n → Fin 4}
    (hK : IsMetric K)
    (hW : ∀ i j : Fin n, i.val < j.val → W i j = getW WPack i.val j.val)
    (hWsym : ∀ i j : Fin n, W i j = W j i)
    (hb : ∀ i : Fin n, b i = cPack.testBit i.val)
    (hmatch : MasksMatch masks K)
    (hchk : checkExcepLeaf n WPack cPack isExcepPair masks = true) :
    isExcepPair = true ∧ n = 6 ∧ (∀ i : Fin n, b i = false) ∧
    (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then W i j * (K i j).val else 0) = 38 ∧
    (∀ i j : Fin n, i ≠ j → (0 < W i j ↔ (K i j).val = 2)) ∧
    (∀ i : Fin n,
      (Finset.univ.filter (fun j => (K i j).val = 2)).card = 4 ∧
      (Finset.univ.filter (fun j => (K i j).val = 3)).card = 1) := by
  unfold checkExcepLeaf at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hEx, hn6⟩, hc0⟩, hw38⟩, hpair⟩, hrows⟩
  subst hn6
  have hb0 : ∀ i : Fin 6, b i = false := by
    intro i
    rw [hb i]
    have h63 : (63 : Nat).testBit i.val = true := by fin_cases i <;> decide
    cases hbi : cPack.testBit i.val
    · rfl
    · exfalso
      have := land_ne_zero_of_testBit hbi h63
      simp [hc0] at this
  have hval_lt : ∀ i j : Fin 6, i.val < j.val →
      (getMask masks i.val j.val = (if 0 < W i j then 4 else 8)) ∧
      ((K i j).val = if 0 < W i j then 2 else 3) := by
    intro i j hij
    have hp := List.all_eq_true.mp
      (List.all_eq_true.mp hpair j.val (List.mem_range.mpr j.isLt))
      i.val (List.mem_range.mpr hij)
    rw [← hW i j hij] at hp
    have hbit := hmatch i j hij
    by_cases hpos : 0 < W i j
    · simp only [gt_iff_lt, hpos, ↓reduceIte, beq_iff_eq] at hp
      refine ⟨by simp [hpos, hp], ?_⟩
      simp only [hpos, ↓reduceIte]
      rw [hp] at hbit
      generalize hk : K i j = v at hbit ⊢
      fin_cases v <;> first | rfl | exact absurd hbit (by decide)
    · simp only [gt_iff_lt, hpos, ↓reduceIte, beq_iff_eq] at hp
      refine ⟨by simp [hpos, hp], ?_⟩
      simp only [hpos, ↓reduceIte]
      rw [hp] at hbit
      generalize hk : K i j = v at hbit ⊢
      fin_cases v <;> first | rfl | exact absurd hbit (by decide)
  have hval_ne : ∀ i j : Fin 6, i ≠ j →
      (getMask masks i.val j.val = (if 0 < W i j then 4 else 8)) ∧
      ((K i j).val = if 0 < W i j then 2 else 3) := by
    intro i j hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hval_lt i j hlt
    · rw [getMask_symm, hWsym i j, hK.symm i j]
      exact hval_lt j i hgt
  have hweight_eq :
      (∑ i : Fin 6, ∑ j : Fin 6, if i.val < j.val then W i j * (K i j).val else 0) = 38 := by
    rw [← hw38]
    unfold wLB
    have houter :
        (List.range 6).foldl
          (fun acc j =>
            (List.range j).foldl
              (fun acc2 i => acc2 + getW WPack i j * minMaskVal (getMask masks i j)) acc) 0 =
        ∑ j : Fin 6, ∑ i : Fin j.val,
          getW WPack i.val j.val * minMaskVal (getMask masks i.val j.val) := by
      have hstep :
          (List.range 6).foldl
            (fun acc j =>
              (List.range j).foldl
                (fun acc2 i => acc2 + getW WPack i j * minMaskVal (getMask masks i j)) acc) 0 =
          (List.range 6).foldl
            (fun acc j =>
              acc + (List.range j).foldl
                (fun acc2 i => acc2 + getW WPack i j * minMaskVal (getMask masks i j)) 0) 0 := by
        congr 1; funext acc j; exact foldl_add_shift _ _ _
      rw [hstep, foldl_range_eq_sum]
      exact Finset.sum_congr rfl (fun j _ => foldl_range_eq_sum j.val _)
    rw [houter, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun (i : Fin 6) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
    · intro b _
      exact ⟨⟨b.val, Nat.lt_trans b.isLt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩,
        Fin.ext rfl⟩
    · intro i hi
      have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
      rw [hW i j hij]
      have ⟨hm, hk⟩ := hval_lt i j hij
      by_cases hpos : 0 < W i j
      · simp only [hpos, ↓reduceIte] at hm hk; rw [hm, hk]; rfl
      · simp only [hpos, ↓reduceIte] at hm hk; rw [hm, hk]; rfl
  refine ⟨hEx, rfl, hb0, hweight_eq, ?_, ?_⟩
  · intro i j hne
    have hk := (hval_ne i j hne).2
    by_cases hpos : 0 < W i j <;> simp [hpos, hk]
  · intro i
    have hrow := List.all_eq_true.mp hrows i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hrow
    have hcard_eq : ∀ (r : Nat) (mr : Nat), (r = 2 ∧ mr = 4) ∨ (r = 3 ∧ mr = 8) →
        (Finset.univ.filter (fun j : Fin 6 => (K i j).val = r)).card =
        ((List.range 6).filter (fun j => j != i.val && getMask masks i.val j == mr)).length := by
      intro r mr hrm
      have hfin :
          (Finset.univ.filter (fun j : Fin 6 => (K i j).val = r)).card =
          ((List.finRange 6).filter (fun j : Fin 6 => decide ((K i j).val = r))).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
        congr 1; ext j; simp
      rw [hfin]
      have hmap : List.range 6 = (List.finRange 6).map Fin.val := by decide
      rw [hmap, List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro j _
      by_cases hij : j = i
      · subst hij
        rw [hK.diag]
        rcases hrm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have hne_val : j.val ≠ i.val := Fin.val_ne_of_ne hij
        have ⟨hm, hk⟩ := hval_ne i j (Ne.symm hij)
        rcases hrm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hpos : 0 < W i j <;> simp [hne_val, hpos, hm, hk]
        · by_cases hpos : 0 < W i j <;> simp [hne_val, hpos, hm, hk]
    exact ⟨(hcard_eq 2 4 (Or.inl ⟨rfl, rfl⟩)).trans hrow.1,
           (hcard_eq 3 8 (Or.inr ⟨rfl, rfl⟩)).trans hrow.2⟩

/-- Main soundness theorem for `checkCert`. -/
theorem checkCert_sound {n WPack cPack : Nat} {canPrinc isExcepPair : Bool}
    {W : Fin n → Fin n → Nat} {b : Fin n → Bool} {K : Fin n → Fin n → Fin 4}
    (hK : IsMetric K)
    (hW : ∀ i j : Fin n, i.val < j.val → W i j = getW WPack i.val j.val)
    (hWsym : ∀ i j : Fin n, W i j = W j i)
    (hb : ∀ i : Fin n, b i = cPack.testBit i.val) :
    ∀ (cert : Cert) (masks : Nat),
      MasksMatch masks K →
      checkCert n WPack cPack canPrinc isExcepPair masks cert = true →
      (canPrinc = true ∧
        ∀ i j : Fin n, i ≠ j →
          (K i j).val = (if b i then 1 else 0) + (if b j then 1 else 0)) ∨
      (∃ π : Equiv.Perm (Fin n),
        2 * orderCost K π <
          ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then W i j * (K i j).val else 0) ∨
      (isExcepPair = true ∧ n = 6 ∧ (∀ i : Fin n, b i = false) ∧
        (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then W i j * (K i j).val else 0) = 38 ∧
        (∀ i j : Fin n, i ≠ j → (0 < W i j ↔ (K i j).val = 2)) ∧
        (∀ i : Fin n,
          (Finset.univ.filter (fun j => (K i j).val = 2)).card = 4 ∧
          (Finset.univ.filter (fun j => (K i j).val = 3)).card = 1))
  | .P, masks, hmatch, hchk =>
    Or.inl (checkPrincLeaf_sound hK hb hmatch hchk)
  | .E, masks, hmatch, hchk =>
    Or.inr (Or.inr (checkExcepLeaf_sound hK hW hWsym hb hmatch hchk))
  | .U a b c, masks, hmatch, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hab, hbc⟩, hc⟩, h0⟩
    let fa : Fin n := ⟨a, by omega⟩
    let fb : Fin n := ⟨b, by omega⟩
    let fc : Fin n := ⟨c, hc⟩
    have h1 := hmatch fa fb hab
    have h2 := triReach_sound
      (by have h := hK.tri fa fc fb; rw [hK.symm fc fb] at h; exact h)
      (hK.tri fa fb fc)
      (by have h := hK.tri fb fa fc; rw [hK.symm fb fa] at h; omega)
      (hmatch fa fc (Nat.lt_trans hab hbc)) (hmatch fb fc hbc)
    have hnz := land_ne_zero_of_testBit h1 h2
    rw [h0] at hnz
    exact absurd hnz (by decide)
  | .N a b c next, masks, hmatch, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hab, hbc⟩, hc⟩, hnext⟩
    exact checkCert_sound hK hW hWsym hb next (narrowTriple masks a b c)
      (hmatch.narrowTriple_sound hK.symm hK.tri hab hbc hc) hnext
  | .S idx m1 m2 c1 c2, masks, hmatch, hchk => by
    unfold checkCert at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcov, h1⟩, h2⟩
    by_cases hex : ∃ i j : Fin n, i.val < j.val ∧ pairIdx i.val j.val = idx ∧
        m1.testBit (K i j).val = true
    · apply checkCert_sound hK hW hWsym hb c1 _ _ h1
      apply hmatch.setMask_of_mem
      intro i j hij heq
      rcases hex with ⟨i0, j0, hlt0, heq0, hm1⟩
      have ⟨hi, hj⟩ := pairIdx_inj hij hlt0 (heq.trans heq0.symm)
      have hfi : i = i0 := Fin.ext hi
      have hfj : j = j0 := Fin.ext hj
      subst hfi; subst hfj
      rw [Nat.testBit_and, Bool.and_eq_true]
      have hp := hmatch i j hij
      unfold getMask at hp
      rw [heq] at hp
      exact ⟨hp, hm1⟩
    · apply checkCert_sound hK hW hWsym hb c2 _ _ h2
      apply hmatch.setMask_of_mem
      intro i j hij heq
      have hp := hmatch i j hij
      unfold getMask at hp
      rw [heq] at hp
      rw [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨hp, ?_⟩
      have hbit := congrArg (fun x => Nat.testBit x (K i j).val) hcov
      rw [Nat.testBit_and, Nat.testBit_or, hp, Bool.true_and, Bool.or_eq_true] at hbit
      rcases hbit with hm1 | hm2
      · exact absurd ⟨i, j, hij, heq, hm1⟩ hex
      · exact hm2
  | .W ord rul, masks, hmatch, hchk =>
    Or.inr (Or.inl (checkPermLeaf_sound hK hW hmatch hchk))

/-! ### Canonical weighted-cut problems and initial masks -/

/-- Packed description of one canonical weighted-cut problem `(n, W, c, canPrinc, isExcepPair)`. -/
structure CanonProb where
  n : Nat
  wPack : Nat
  cPack : Nat
  canPrinc : Bool
  isExcepPair : Bool
  deriving DecidableEq

/-- Initial 4-bit rank masks determined by `WPack` and cut bits `cPack`. -/
def initMasksOf (n WPack cPack : Nat) : Nat :=
  (List.range n).foldl
    (fun acc j =>
      (List.range j).foldl
        (fun acc2 i =>
          let w := getW WPack i j
          let m := if w == 0 then 15 else if cPack.testBit i == cPack.testBit j then 4 else 10
          setMaskIdx acc2 (pairIdx i j) m)
        acc)
    0

/-- Check a certificate starting from the canonical initial masks of `p`. -/
def checkCanonProb (p : CanonProb) (cert : Cert) : Bool :=
  checkCert p.n p.wPack p.cPack p.canPrinc p.isExcepPair
    (initMasksOf p.n p.wPack p.cPack) cert

private lemma initMasksOf_inner_getMask (WPack cPack j k : Nat) (hkj : k ≤ j) (acc : Nat)
    (a b : Nat) (hab : a < b) (hbj : b = j → k ≤ a) :
    (getMask
      ((List.range k).foldl
        (fun acc2 i =>
          let w := getW WPack i j
          let m := if w == 0 then 15 else if cPack.testBit i == cPack.testBit j then 4 else 10
          setMaskIdx acc2 (pairIdx i j) m)
        acc) a b) = getMask acc a b := by
  induction k generalizing acc with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hne : pairIdx a b ≠ pairIdx m j := by
      intro heq
      by_cases hbm : b = j
      · have hle : m + 1 ≤ a := hbj hbm
        have ⟨ha, _⟩ := pairIdx_inj hab (by omega : m < j) heq
        omega
      · have ⟨_, hbj2⟩ := pairIdx_inj hab (by omega : m < j) heq
        exact hbm hbj2
    have hprev := ih (by omega) acc (fun h => Nat.le_of_succ_le (hbj h))
    rw [← hprev]
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 4
    · rw [testBit_getMask _ _ _ _ hr, testBit_getMask _ _ _ _ hr,
        testBit_setMaskIdx_ne _ _ _ _ _ hr hne]
    · have hge : 4 ≤ r := Nat.le_of_not_lt hr
      unfold getMask
      rw [testBit_and_15_ge _ _ hge, testBit_and_15_ge _ _ hge]

private lemma initMasksOf_inner_hit (WPack cPack j k : Nat) (acc : Nat)
    (a : Nat) (hak : a < k) (hkj : k ≤ j) :
    getMask
      ((List.range k).foldl
        (fun acc2 i =>
          let w := getW WPack i j
          let m := if w == 0 then 15 else if cPack.testBit i == cPack.testBit j then 4 else 10
          setMaskIdx acc2 (pairIdx i j) m)
        acc) a j =
      (if getW WPack a j == 0 then 15
       else if cPack.testBit a == cPack.testBit j then 4 else 10) := by
  induction k generalizing acc with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases ham : a = m
    · subst ham
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r < 4
      · rw [testBit_getMask _ _ _ _ hr, testBit_setMaskIdx_same _ _ _ _ hr]
      · have hge : 4 ≤ r := Nat.le_of_not_lt hr
        unfold getMask
        rw [testBit_and_15_ge _ _ hge]
        symm
        split
        · exact Nat.testBit_lt_two_pow (by
            have : 16 ≤ 2 ^ r := calc 16 = 2 ^ 4 := by decide
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
            omega)
        · split
          · exact Nat.testBit_lt_two_pow (by
              have : 16 ≤ 2 ^ r := calc 16 = 2 ^ 4 := by decide
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
              omega)
          · exact Nat.testBit_lt_two_pow (by
              have : 16 ≤ 2 ^ r := calc 16 = 2 ^ 4 := by decide
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
              omega)
    · have hlt : a < m := by omega
      have hne : pairIdx a j ≠ pairIdx m j := by
        intro heq
        have ⟨h, _⟩ := pairIdx_inj (by omega : a < j) (by omega : m < j) heq
        exact ham h
      rw [← ih acc hlt (by omega)]
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r < 4
      · rw [testBit_getMask _ _ _ _ hr, testBit_getMask _ _ _ _ hr,
          testBit_setMaskIdx_ne _ _ _ _ _ hr hne]
      · have hge : 4 ≤ r := Nat.le_of_not_lt hr
        unfold getMask
        rw [testBit_and_15_ge _ _ hge, testBit_and_15_ge _ _ hge]

private lemma initMasksOf_getMask (n WPack cPack a b : Nat) (hab : a < b) (hbn : b < n) :
    getMask (initMasksOf n WPack cPack) a b =
      (if getW WPack a b == 0 then 15
       else if cPack.testBit a == cPack.testBit b then 4 else 10) := by
  unfold initMasksOf
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hbm : b = m
    · subst hbm
      exact initMasksOf_inner_hit WPack cPack b b _ a hab (Nat.le_refl b)
    · have hlt : b < m := by omega
      rw [initMasksOf_inner_getMask WPack cPack m m (Nat.le_refl m) _ a b hab
        (fun h => absurd h hbm)]
      exact ih hlt

theorem masksMatch_initMasksOf {n WPack cPack : Nat}
    {W : Fin n → Fin n → Nat} {b : Fin n → Bool} {K : Fin n → Fin n → Fin 4}
    (hW : ∀ i j : Fin n, i.val < j.val → W i j = getW WPack i.val j.val)
    (hb : ∀ i : Fin n, b i = cPack.testBit i.val)
    (hpar : ∀ i j : Fin n, 0 < W i j →
      if b i = b j then (K i j).val = 2 else (K i j).val = 1 ∨ (K i j).val = 3) :
    MasksMatch (initMasksOf n WPack cPack) K := by
  intro i j hij
  rw [initMasksOf_getMask n WPack cPack i.val j.val hij j.isLt, ← hW i j hij, ← hb i, ← hb j]
  by_cases hw0 : W i j = 0
  · simp only [hw0, beq_self_eq_true, ↓reduceIte]
    generalize K i j = v
    fin_cases v <;> decide
  · have hpos : 0 < W i j := Nat.pos_of_ne_zero hw0
    have hwb : (W i j == 0) = false := beq_false_of_ne hw0
    simp only [hwb, Bool.false_eq_true, ↓reduceIte]
    have hp := hpar i j hpos
    by_cases hbe : b i = b j
    · simp only [hbe, beq_self_eq_true, ↓reduceIte] at hp ⊢
      rw [hp]; decide
    · have hbb : (b i == b j) = false := beq_false_of_ne hbe
      simp only [hbe, ↓reduceIte] at hp
      simp only [hbb, Bool.false_eq_true, ↓reduceIte]
      rcases hp with h1 | h3
      · rw [h1]; decide
      · rw [h3]; decide

end CubicCensus
