import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
Local analytic strict-contraction step from `writeup/cubic-parity.md` §6.

Scope note: this file states ONLY the finite strict-contraction step in §6
(assuming the product form of the centered operator bound on a finite probability
space). It does not formalize the matrix Fourier counts, the parity construction,
the polylogarithmic `L^{3/2} → L^3` bound for `W - J`, or the regular completion
in §7.
-/

namespace CubicParity

/-- Expectation of `h` under atom masses `μ` on a finite type `ι`. -/
def E {ι : Type*} [Fintype ι] (μ : ι → ℝ) (h : ι → ℝ) : ℝ :=
  ∑ i : ι, μ i * h i

/-- A finite probability distribution on `ι` with strictly positive masses. -/
structure FiniteProb {ι : Type*} [Fintype ι] (μ : ι → ℝ) : Prop where
  pos : ∀ i, 0 < μ i
  sum_one : ∑ i : ι, μ i = 1

/-- A function is nonconstant if it takes at least two distinct values. -/
def Nonconstant {ι : Type*} (f : ι → ℝ) : Prop :=
  ∃ i j : ι, f i ≠ f j

/-- Minimal operator hypotheses (shift invariance `T (h - 1) = T h - 1` in lieu of linearity,
mean preservation, and nonnegativity). -/
structure IsShiftMarkov {ι : Type*} [Fintype ι] (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) : Prop where
  map_sub_one : ∀ h i, T (fun j => h j - 1) i = T h i - 1
  preserves_mean : ∀ h, E μ (T h) = E μ h
  nonneg : ∀ h, (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ T h i

/-- Linear Markov operator on `(ι, μ)`: linear, `T 1 = 1`, `E (T h) = E h`, and nonnegative. -/
structure IsMarkov {ι : Type*} [Fintype ι] (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) : Prop where
  map_add : ∀ g h i, T (fun j => g j + h j) i = T g i + T h i
  map_smul : ∀ (c : ℝ) (h : ι → ℝ) i, T (fun j => c * h j) i = c * T h i
  map_one : ∀ i, T (fun _ => 1) i = 1
  preserves_mean : ∀ h, E μ (T h) = E μ h
  nonneg : ∀ h, (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ T h i

/-- Product form of the centered operator bound:
`10^6 (E |T(uv) - E(uv)|³)² ≤ (E u²)³ (E v⁶)` for all real `u, v`.
Follows by Hölder's inequality from the centered `L^{3/2} → L^3` bound in §6. -/
def ProdCenteredBound {ι : Type*} [Fintype ι] (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ u v : ι → ℝ,
    (10 : ℝ) ^ 6 *
      (E μ (fun i => |T (fun j => u j * v j) i - E μ (fun j => u j * v j)| ^ 3)) ^ 2 ≤
    (E μ (fun i => u i ^ 2)) ^ 3 * E μ (fun i => v i ^ 6)

/-- Finite strict-contraction theorem (shift-invariance form). -/
def StrictContractionShift (ι : Type*) [Fintype ι] : Prop :=
  ∀ (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (f : ι → ℝ),
    FiniteProb μ →
    IsShiftMarkov μ T →
    ProdCenteredBound μ T →
    (∀ i, 0 ≤ f i) →
    E μ (fun i => f i ^ 3) = 1 →
    Nonconstant f →
    E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1

/-- Finite strict-contraction theorem (linear Markov form). -/
def StrictContraction (ι : Type*) [Fintype ι] : Prop :=
  ∀ (μ : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (f : ι → ℝ),
    FiniteProb μ →
    IsMarkov μ T →
    ProdCenteredBound μ T →
    (∀ i, 0 ≤ f i) →
    E μ (fun i => f i ^ 3) = 1 →
    Nonconstant f →
    E μ (fun i => |T (fun j => f j ^ 2) i| ^ 3) < 1

end CubicParity
