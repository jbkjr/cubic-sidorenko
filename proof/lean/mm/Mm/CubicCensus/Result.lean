import Mm.CubicCensus.Exceptions

/-!
The elementary rank-profile test in §3. The failure condition below means that
no permutation gives strict saving. The exceptional configurations still require
the separate algebraic point count in the paper.
-/

namespace CubicCensus

/-- Exact characterization of the nonprincipal profiles on which the elementary
insertion argument cannot by itself give a strict saving. -/
theorem classification {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    (K : Fin n → Fin n → Fin 4) (h : ValidProfile φ b K) :
    (¬ IsPrincipal φ b K ∧ ¬ ∃ π : Equiv.Perm (Fin n),
      2 * orderCost K π < interpartWeight φ K) ↔ IsExceptionalOctahedron φ b K := by
  constructor
  · rintro ⟨np, fail⟩
    rcases cubic_census_bound n φ b K h with hp | strict | oct
    · exact False.elim (np hp)
    · exact False.elim (fail strict)
    · exact oct
  · intro oct
    obtain ⟨np, lower, _⟩ := exceptional_sharpness.1 n φ b K h oct
    refine ⟨np, ?_⟩
    rintro ⟨π, better⟩
    rw [oct.2.2.2.1] at better
    exact Nat.not_lt_of_ge (lower π) better

/-- If one removed the octahedral exception entirely, the claimed implication
would already fail at the first listed pair. -/
theorem need_exception :
    ∃ (φ : Fin 7 → Fin 6) (b : Fin 6 → Bool) (K : Fin 6 → Fin 6 → Fin 4),
      ValidProfile φ b K ∧ ¬ IsPrincipal φ b K ∧
      (∀ π : Equiv.Perm (Fin 6), interpartWeight φ K ≤ 2 * orderCost K π) := by
  obtain ⟨φ, b, K, valid, ox, _⟩ :=
    exceptional_sharpness.2 {0, 4} (by decide)
  obtain ⟨np, lower, _⟩ := exceptional_sharpness.1 6 φ b K valid ox
  exact ⟨φ, b, K, valid, np, by rw [ox.2.2.2.1]; exact lower⟩

end CubicCensus

#print axioms CubicCensus.classification
#print axioms CubicCensus.need_exception
