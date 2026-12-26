import Mm.CubicCensus.Bound

/-!
Finite statements used by the cubic Sidorenko construction.

This restatement exposes the block, cut, rank and cost conventions at the boundary.
It is an implication about finite profiles, not a bound on the number of points
of an algebraic variety. See Challenge for the graph and the insertion rules.
-/

namespace CubicCensus

/-- Under the hypotheses of the rank check in §3, failure of every strict
insertion bound for a nonprincipal profile forces the specified octahedron. -/
theorem obstruction {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    (K : Fin n → Fin n → Fin 4)
    (lo : 2 ≤ n) (hi : n ≤ 6)
    (onto : Function.Surjective φ)
    (connected : ∀ i, ConnectedInT (fiber φ i))
    (large : ¬ IsSmall φ → ∀ i, b i = false)
    (anchor : ∃ i, 2 ≤ (fiber φ i).card ∧ b i = false)
    (diag : ∀ i, K i i = 0) (symm : ∀ i j, K i j = K j i)
    (edges : ∀ i j, 0 < blockWeight φ i j →
      if b i = b j then (K i j).val = 2 else (K i j).val = 1 ∨ (K i j).val = 3)
    (triangle : ∀ i j k, (K i k).val ≤ (K i j).val + (K j k).val)
    (nonprincipal : ¬ IsPrincipal φ b K)
    (stuck : ∀ π : Equiv.Perm (Fin n), interpartWeight φ K ≤ 2 * orderCost K π) :
    n = 6 ∧
    (∀ i, b i = false) ∧
    (∃ a, fiber φ a ∈ ([{0,4}, {2,3}, {2,4}, {3,5}] : List (Finset (Fin 7))) ∧
      ∀ j, j ≠ a → (fiber φ j).card = 1) ∧
    interpartWeight φ K = 38 ∧
    (∀ i j, i ≠ j → (0 < blockWeight φ i j ↔ (K i j).val = 2)) ∧
    (∀ i, (Finset.univ.filter (fun j => (K i j).val = 2)).card = 4 ∧
      (Finset.univ.filter (fun j => (K i j).val = 3)).card = 1) := by
  have hv : ValidProfile φ b K :=
    ⟨lo, hi, ⟨onto, connected⟩, large, anchor, diag, symm, edges, triangle⟩
  rcases cubic_census_bound n φ b K hv with principal | ⟨π, hπ⟩ | exceptional
  · exact False.elim (nonprincipal principal)
  · exact False.elim (Nat.not_lt_of_ge (stuck π) hπ)
  · exact exceptional

end CubicCensus

#print axioms CubicCensus.cubic_census_bound
#print axioms CubicCensus.obstruction
#print axioms CubicCensus.geometry_section1
#print axioms CubicCensus.bell7_set_partitions
#print axioms CubicCensus.row_part_counts
