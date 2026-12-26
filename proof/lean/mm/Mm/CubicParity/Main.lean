import Mm.CubicParity.Challenge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of the local finite strict-contraction step from `writeup/cubic-parity.md` §6.

Scope note: this proves only the local finite strict-contraction inequality in §6
under the product form of the centered operator bound. It does not formalize the
rest of `writeup/cubic-parity.md` (matrix Fourier analysis, parity construction,
polylogarithmic operator-norm bound, or §7 regular completion).
-/

namespace CubicParity

private lemma E_const {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : FiniteProb μ) (c : ℝ) :
    E μ (fun _ => c) = c := by
  simp [E, ← Finset.sum_mul, hμ.sum_one]

private lemma E_add {ι : Type*} [Fintype ι] (μ g h : ι → ℝ) :
    E μ (fun i => g i + h i) = E μ g + E μ h := by
  simp [E, mul_add, Finset.sum_add_distrib]

private lemma E_sub {ι : Type*} [Fintype ι] (μ g h : ι → ℝ) :
    E μ (fun i => g i - h i) = E μ g - E μ h := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

private lemma E_smul {ι : Type*} [Fintype ι] (μ : ι → ℝ) (c : ℝ) (h : ι → ℝ) :
    E μ (fun i => c * h i) = c * E μ h := by
  simp [E, Finset.mul_sum, mul_left_comm]

private lemma E_mono {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : FiniteProb μ)
    {g h : ι → ℝ} (hle : ∀ i, g i ≤ h i) :
    E μ g ≤ E μ h := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hle i) (le_of_lt (hμ.pos i))

private lemma E_nonneg {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : FiniteProb μ)
    {h : ι → ℝ} (h0 : ∀ i, 0 ≤ h i) :
    0 ≤ E μ h := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (le_of_lt (hμ.pos i)) (h0 i)

private lemma E_pos_of_exists_pos {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : FiniteProb μ)
    {h : ι → ℝ} (h0 : ∀ i, 0 ≤ h i) (hex : ∃ i, 0 < h i) :
    0 < E μ h := by
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (le_of_lt (hμ.pos i)) (h0 i))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hμ.pos i₀) hi₀⟩

/-- On any finite probability space, `Nonconstant f` is equivalent to not being constant. -/
theorem nonconstant_iff_not_exists_const {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : FiniteProb μ) (f : ι → ℝ) :
    Nonconstant f ↔ ¬ ∃ c : ℝ, ∀ i, f i = c := by
  constructor
  · rintro ⟨i, j, hij⟩ ⟨c, hc⟩
    exact hij ((hc i).trans (hc j).symm)
  · intro hnc
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := hμ.sum_one
      rw [hempty, Finset.sum_empty] at h0
      linarith
    rcases hne with ⟨i₀, _⟩
    have hnot : ¬ ∀ j, f j = f i₀ := fun hall => hnc ⟨f i₀, hall⟩
    rcases Classical.not_forall.mp hnot with ⟨j, hj⟩
    exact ⟨j, i₀, hj⟩

private lemma v6_pointwise {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) ^ 3 ≤ 4 * (x ^ 3 + 1) := by
  have h : 0 ≤ 3 * (x - 1) ^ 2 * (x + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg (x - 1))) (by linarith)
  linarith

private lemma s_mul_sq_le_abs_cube_add_cube {s x : ℝ} (hs : 0 ≤ s) :
    s * x ^ 2 ≤ |x| ^ 3 + s ^ 3 := by
  have habs : 0 ≤ |x| := abs_nonneg x
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  by_cases h : |x| ≤ s
  · have h1 : |x| ^ 2 ≤ s ^ 2 := by nlinarith
    have h2 : s * |x| ^ 2 ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left h1 hs
    have h3 : 0 ≤ |x| ^ 3 := pow_nonneg habs 3
    nlinarith
  · have h' : s ≤ |x| := le_of_not_ge h
    have h1 : s * |x| ^ 2 ≤ |x| * |x| ^ 2 := mul_le_mul_of_nonneg_right h' (sq_nonneg |x|)
    have h2 : 0 ≤ s ^ 3 := pow_nonneg hs 3
    nlinarith

private lemma cube_le_abs_cube (x : ℝ) : x ^ 3 ≤ |x| ^ 3 := by
  have h1 : x ≤ |x| := le_abs_self x
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h3 : 0 ≤ x ^ 2 := sq_nonneg x
  have h4 : x * x ^ 2 ≤ |x| * x ^ 2 := mul_le_mul_of_nonneg_right h1 h3
  calc
    x ^ 3 = x * x ^ 2 := by ring
    _ ≤ |x| * x ^ 2 := h4
    _ = |x| * |x| ^ 2 := by rw [h2]
    _ = |x| ^ 3 := by ring

/-- Every linear Markov operator satisfies the shift-invariance hypotheses. -/
theorem IsMarkov.toShiftMarkov {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    {T : (ι → ℝ) → (ι → ℝ)} (hT : IsMarkov μ T) : IsShiftMarkov μ T where
  map_sub_one := fun h i => by
    have hfun : (fun j => h j - 1) = (fun j => h j + (-1 : ℝ) * (1 : ℝ)) := by
      funext j
      ring
    rw [hfun, hT.map_add, hT.map_smul, hT.map_one]
    ring
  preserves_mean := hT.preserves_mean
  nonneg := hT.nonneg

/-- Core proof of the finite strict-contraction step (shift-invariance form). -/
theorem strict_contraction_shift (ι : Type*) [Fintype ι] :
    StrictContractionShift ι := by
  intro μ T f hμ hT hB hf0 hf3 hnc
  set a : ℝ := E μ (fun i => f i ^ 2) with ha_def
  have ha0 : 0 ≤ a := E_nonneg hμ (fun i => sq_nonneg (f i))
  have hE_poly : E μ (fun i => (f i - 1) ^ 2 * (2 * f i + 1)) = 3 * (1 - a) := by
    have hfun : (fun i => (f i - 1) ^ 2 * (2 * f i + 1)) =
        (fun i => (2 * f i ^ 3 - 3 * f i ^ 2) + 1) := by
      funext i
      ring
    rw [hfun, E_add, E_sub, E_smul, E_smul, E_const hμ 1, hf3, ← ha_def]
    ring
  have hne_one : ∃ i, f i ≠ 1 := by
    rcases hnc with ⟨i, j, hij⟩
    by_cases hi : f i = 1
    · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  have ha_lt : a < 1 := by
    have hpos : 0 < E μ (fun i => (f i - 1) ^ 2 * (2 * f i + 1)) := by
      apply E_pos_of_exists_pos hμ
      · intro i
        exact mul_nonneg (sq_nonneg (f i - 1)) (by linarith [hf0 i])
      · rcases hne_one with ⟨i₀, hi₀⟩
        exact ⟨i₀, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)) (by linarith [hf0 i₀])⟩
    linarith [hE_poly, hpos]
  let u : ι → ℝ := fun i => (f i - 1) * Real.sqrt (f i + 1)
  let v : ι → ℝ := fun i => Real.sqrt (f i + 1)
  have huv : (fun i => u i * v i) = (fun i => f i ^ 2 - 1) := by
    funext i
    have hsq : Real.sqrt (f i + 1) * Real.sqrt (f i + 1) = f i + 1 :=
      Real.mul_self_sqrt (by linarith [hf0 i])
    dsimp [u, v]
    calc
      (f i - 1) * Real.sqrt (f i + 1) * Real.sqrt (f i + 1)
          = (f i - 1) * (Real.sqrt (f i + 1) * Real.sqrt (f i + 1)) := by ring
      _ = (f i - 1) * (f i + 1) := by rw [hsq]
      _ = f i ^ 2 - 1 := by ring
  have hEu2_nonneg : 0 ≤ E μ (fun i => u i ^ 2) :=
    E_nonneg hμ (fun i => sq_nonneg (u i))
  have hEu2 : E μ (fun i => u i ^ 2) ≤ 3 * (1 - a) := by
    rw [← hE_poly]
    apply E_mono hμ
    intro i
    have hsq : Real.sqrt (f i + 1) ^ 2 = f i + 1 :=
      Real.sq_sqrt (by linarith [hf0 i])
    have hu2 : u i ^ 2 = (f i - 1) ^ 2 * (f i + 1) := by
      dsimp [u]
      rw [mul_pow, hsq]
    rw [hu2]
    nlinarith [sq_nonneg (f i - 1), hf0 i]
  have hEv6_nonneg : 0 ≤ E μ (fun i => v i ^ 6) :=
    E_nonneg hμ (fun i => pow_nonneg (Real.sqrt_nonneg (f i + 1)) 6)
  have hEv6 : E μ (fun i => v i ^ 6) ≤ 8 := by
    have hle : E μ (fun i => v i ^ 6) ≤ E μ (fun i => 4 * (f i ^ 3 + 1)) := by
      apply E_mono hμ
      intro i
      have hsq : Real.sqrt (f i + 1) ^ 2 = f i + 1 :=
        Real.sq_sqrt (by linarith [hf0 i])
      have hv6 : v i ^ 6 = (f i + 1) ^ 3 := by
        dsimp [v]
        calc
          Real.sqrt (f i + 1) ^ 6 = (Real.sqrt (f i + 1) ^ 2) ^ 3 := by ring
          _ = (f i + 1) ^ 3 := by rw [hsq]
      rw [hv6]
      exact v6_pointwise (hf0 i)
    have hval : E μ (fun i => 4 * (f i ^ 3 + 1)) = 8 := by
      rw [E_smul, E_add, E_const hμ 1, hf3]
      ring
    linarith
  let b : ι → ℝ := fun i => T (fun j => f j ^ 2) i - a
  have hEuv : E μ (fun j => u j * v j) = a - 1 := by
    rw [huv, E_sub, E_const hμ 1, ← ha_def]
  have hTuv_sub : ∀ i, T (fun j => u j * v j) i - E μ (fun j => u j * v j) = b i := by
    intro i
    rw [hEuv, huv, hT.map_sub_one (fun j => f j ^ 2) i]
    dsimp [b]
    ring
  have hEb : E μ b = 0 := by
    change E μ (fun i => T (fun j => f j ^ 2) i - a) = 0
    rw [E_sub, hT.preserves_mean, E_const hμ a, ← ha_def]
    ring
  set s : ℝ := Real.sqrt (1 - a) / 4 with hs_def
  have hd_pos : 0 < 1 - a := by linarith
  have hs_pos : 0 < s := by
    rw [hs_def]
    exact div_pos (Real.sqrt_pos.mpr hd_pos) (by linarith)
  have hs_sq : s ^ 2 = (1 - a) / 16 := by
    rw [hs_def, div_pow, Real.sq_sqrt (le_of_lt hd_pos)]
    ring
  have hs_le : s ≤ 1 / 4 := by
    have hrt : Real.sqrt (1 - a) ≤ 1 := by
      calc
        Real.sqrt (1 - a) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    rw [hs_def]
    linarith
  have hEb3_nonneg : 0 ≤ E μ (fun i => |b i| ^ 3) :=
    E_nonneg hμ (fun i => pow_nonneg (abs_nonneg (b i)) 3)
  have hEb3 : E μ (fun i => |b i| ^ 3) ≤ s ^ 3 := by
    have hprod := hB u v
    have hfun_b : (fun i => |T (fun j => u j * v j) i - E μ (fun j => u j * v j)| ^ 3) =
        (fun i => |b i| ^ 3) := by
      funext i
      rw [hTuv_sub i]
    rw [hfun_b] at hprod
    have hEu2_cubed : (E μ (fun i => u i ^ 2)) ^ 3 ≤ (3 * (1 - a)) ^ 3 :=
      pow_le_pow_left₀ hEu2_nonneg hEu2 3
    have h216 : (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) ≤ 216 * (1 - a) ^ 3 := by
      have hstep1 :
          (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) ≤
            (3 * (1 - a)) ^ 3 * 8 :=
        mul_le_mul hEu2_cubed hEv6 hEv6_nonneg (pow_nonneg (by linarith) 3)
      linarith
    have hs6 : (s ^ 3) ^ 2 = (1 - a) ^ 3 / 4096 := by
      calc
        (s ^ 3) ^ 2 = (s ^ 2) ^ 3 := by ring
        _ = ((1 - a) / 16) ^ 3 := by rw [hs_sq]
        _ = (1 - a) ^ 3 / 4096 := by ring
    have hcmp : 216 * (1 - a) ^ 3 ≤ (10 : ℝ) ^ 6 * (s ^ 3) ^ 2 := by
      rw [hs6]
      have hd3 : 0 ≤ (1 - a) ^ 3 := pow_nonneg (le_of_lt hd_pos) 3
      linarith
    have hsq_le : (E μ (fun i => |b i| ^ 3)) ^ 2 ≤ (s ^ 3) ^ 2 := by
      have hscaled : (10 : ℝ) ^ 6 * (E μ (fun i => |b i| ^ 3)) ^ 2 ≤ (10 : ℝ) ^ 6 * (s ^ 3) ^ 2 :=
        le_trans hprod (le_trans h216 hcmp)
      linarith
    have hs3_nonneg : 0 ≤ s ^ 3 := pow_nonneg (le_of_lt hs_pos) 3
    nlinarith
  have hEb2 : E μ (fun i => b i ^ 2) ≤ 2 * s ^ 2 := by
    have hle : E μ (fun i => s * b i ^ 2) ≤ E μ (fun i => |b i| ^ 3 + s ^ 3) :=
      E_mono hμ (fun i => s_mul_sq_le_abs_cube_add_cube (le_of_lt hs_pos))
    rw [E_smul, E_add, E_const hμ (s ^ 3)] at hle
    have h2 : s * E μ (fun i => b i ^ 2) ≤ s * (2 * s ^ 2) := by
      nlinarith [hEb3, hle]
    nlinarith [hs_pos, h2]
  have hT_abs : (fun i => |T (fun j => f j ^ 2) i| ^ 3) =
      (fun i => (a ^ 3 + 3 * a ^ 2 * b i) + (3 * a * b i ^ 2 + b i ^ 3)) := by
    funext i
    have hnn : 0 ≤ T (fun j => f j ^ 2) i :=
      hT.nonneg (fun j => f j ^ 2) (fun j => sq_nonneg (f j)) i
    rw [abs_of_nonneg hnn]
    have hsplit : T (fun j => f j ^ 2) i = a + b i := by
      dsimp [b]
      ring
    rw [hsplit]
    ring
  have hE_expand :
      E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) =
        a ^ 3 + 3 * a * E μ (fun i => b i ^ 2) + E μ (fun i => b i ^ 3) := by
    rw [hT_abs, E_add, E_add, E_add, E_const hμ (a ^ 3), E_smul, E_smul, hEb]
    ring
  have hEb3_raw : E μ (fun i => b i ^ 3) ≤ E μ (fun i => |b i| ^ 3) :=
    E_mono hμ (fun i => cube_le_abs_cube (b i))
  have hbound : E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) ≤ a ^ 3 + 6 * a * s ^ 2 + s ^ 3 := by
    nlinarith [hE_expand, hEb3_raw, hEb2, hEb3, ha0]
  have hs3_le : s ^ 3 ≤ (1 - a) / 64 := by
    have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
    have h1 : s ^ 3 = s ^ 2 * s := by ring
    rw [h1, hs_sq]
    nlinarith [hd_pos, hs_le]
  have hfinal_gap : 0 < (1 - a) * (63 / 64 + 5 / 8 * a + a ^ 2) :=
    mul_pos hd_pos (by nlinarith [sq_nonneg a, ha0])
  nlinarith [hbound, hs_sq, hs3_le, hfinal_gap]

/-- Main finite strict-contraction theorem for linear Markov operators. -/
theorem strict_contraction (ι : Type*) [Fintype ι] :
    StrictContraction ι :=
  fun μ T f hμ hT => strict_contraction_shift ι μ T f hμ hT.toShiftMarkov

/-- Equivalent form without absolute values (using nonnegativity of `T (f ^ 2)`). -/
theorem strict_contraction_no_abs {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (f : ι → ℝ)
    (hμ : FiniteProb μ) (hT : IsMarkov μ T) (hB : ProdCenteredBound μ T)
    (hf0 : ∀ i, 0 ≤ f i) (hf3 : E μ (fun i => f i ^ 3) = 1) (hnc : Nonconstant f) :
    E μ (fun i => (T (fun j => f j ^ 2) i) ^ 3) < 1 := by
  have h := strict_contraction ι μ T f hμ hT hB hf0 hf3 hnc
  have heq : (fun i => (T (fun j => f j ^ 2) i) ^ 3) =
      (fun i => |T (fun j => f j ^ 2) i| ^ 3) := by
    funext i
    rw [abs_of_nonneg (hT.nonneg (fun j => f j ^ 2) (fun j => sq_nonneg (f j)) i)]
  rw [heq]
  exact h

/-- Explicit rational 2-point witness showing that the hypotheses of `strict_contraction`
are non-vacuous (`μ = (7/8, 1/8)`, `T = E_μ`, `f = (0, 2)`). -/
theorem strict_contraction_nonvacuous :
    ∃ (μ : Bool → ℝ) (T : (Bool → ℝ) → (Bool → ℝ)) (f : Bool → ℝ),
      FiniteProb μ ∧ IsMarkov μ T ∧ ProdCenteredBound μ T ∧
      (∀ i, 0 ≤ f i) ∧ E μ (fun i => f i ^ 3) = 1 ∧ Nonconstant f := by
  let μ : Bool → ℝ := fun b => if b then 1 / 8 else 7 / 8
  let T : (Bool → ℝ) → (Bool → ℝ) := fun h _ => E μ h
  let f : Bool → ℝ := fun b => if b then 2 else 0
  have hμ : FiniteProb μ := by
    refine ⟨?_, ?_⟩
    · intro b
      cases b <;> dsimp [μ] <;> linarith
    · simp [μ]
      ring
  refine ⟨μ, T, f, hμ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g h _
      exact E_add μ g h
    · intro c h _
      exact E_smul μ c h
    · intro _
      exact E_const hμ 1
    · intro h
      exact E_const hμ (E μ h)
    · intro h hh _
      exact E_nonneg hμ hh
  · intro u v
    have hzero : E μ (fun i => |T (fun j => u j * v j) i - E μ (fun j => u j * v j)| ^ 3) = 0 := by
      simp [T, E]
    rw [hzero]
    have hu : 0 ≤ E μ (fun i => u i ^ 2) := E_nonneg hμ (fun i => sq_nonneg (u i))
    have hv : 0 ≤ E μ (fun i => v i ^ 6) :=
      E_nonneg hμ (fun i => by
        have h : v i ^ 6 = (v i ^ 3) ^ 2 := by ring
        rw [h]
        exact sq_nonneg (v i ^ 3))
    have hprod : 0 ≤ (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6) :=
      mul_nonneg (pow_nonneg hu 3) hv
    linarith
  · intro b
    cases b <;> dsimp [f] <;> linarith
  · simp [E, μ, f]
    ring
  · refine ⟨true, false, ?_⟩
    dsimp [f]
    linarith

#print axioms strict_contraction_shift
#print axioms strict_contraction
#print axioms strict_contraction_no_abs
#print axioms strict_contraction_nonvacuous

end CubicParity
