import Mm.CubicCensus.Main

/-!
Sharpness of the four exceptions in the *elementary* recurrence.
The four examples below are rank profiles only. No existence of matrices
having all of the specified ranks is assumed or asserted.
-/

namespace CubicCensus

private abbrev V := Fin 6
private abbrev R := V → V → Fin 4

private def six (a b c d e f : V) (i : V) : V :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private def oct (o : V → V) (i j : V) : Fin 4 :=
  if i = j then 0 else if o i = j then 3 else 2

private def idOrd : Equiv.Perm V := Equiv.refl V
private def altOrd : Equiv.Perm V := Equiv.swap 3 4

-- An ordering of the vertices of an octahedron is a perfect matching of
-- the six positions (the opposite pairs). Only the last two positions matter.
private theorem last_pair (o : V → V) (h : ∀ i, o i ≠ i ∧ o (o i) = i) :
    orderCost (oct o) idOrd = (if o 4 = 5 then 20 else 19) ∧
    (o 4 = 5 → orderCost (oct o) altOrd = 19) := by
  have small : ∀ a b c d e f : V,
      let p := six a b c d e f
      (∀ i, p i ≠ i ∧ p (p i) = i) →
      orderCost (oct p) idOrd = (if p 4 = 5 then 20 else 19) ∧
      (p 4 = 5 → orderCost (oct p) altOrd = 19) := by decide
  have e : six (o 0) (o 1) (o 2) (o 3) (o 4) (o 5) = o := by
    funext i
    fin_cases i <;> rfl
  have t := small (o 0) (o 1) (o 2) (o 3) (o 4) (o 5)
  dsimp only at t
  rw [e] at t
  exact t h

private theorem matching_of_ranks (K : R)
    (hd : ∀ i, K i i = 0) (hs : ∀ i j, K i j = K j i)
    (hc : ∀ i, (Finset.univ.filter (fun j => (K i j).val = 2)).card = 4 ∧
      (Finset.univ.filter (fun j => (K i j).val = 3)).card = 1) :
    ∃ o : V → V, (∀ i, o i ≠ i ∧ o (o i) = i) ∧ K = oct o := by
  have one : ∀ i, ∃ j, ∀ k, (K i k).val = 3 ↔ k = j := by
    intro i
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (hc i).2
    refine ⟨j,fun k => ?_⟩
    have ht := Finset.ext_iff.mp hj k
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using ht
  let o : V → V := fun i => Classical.choose (one i)
  have ho : ∀ i k, (K i k).val = 3 ↔ k = o i := fun i => Classical.choose_spec (one i)
  have h3 : ∀ i, (K i (o i)).val = 3 := fun i => (ho i _).mpr rfl
  have hn : ∀ i, o i ≠ i := by
    intro i he
    have h := h3 i
    rw [he,hd] at h
    exact absurd h (by decide : ¬(0 : Fin 4).val = 3)
  have hi : ∀ i, o (o i) = i := by
    intro i
    apply Eq.symm
    apply (ho (o i) i).mp
    rw [hs]
    exact h3 i
  refine ⟨o,fun i => ⟨hn i,hi i⟩,?_⟩
  funext i j
  let A := Finset.univ.filter (fun k => (K i k).val = 2)
  let B := ((Finset.univ : Finset V).erase i).erase (o i)
  have sub : A ⊆ B := by
    intro k hk
    have h2 := (Finset.mem_filter.mp hk).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · intro he
      rw [he,h3] at h2
      exact absurd h2 (by decide : ¬(3 : Nat) = 2)
    · intro he
      rw [he,hd] at h2
      exact absurd h2 (by decide : ¬(0 : Fin 4).val = 2)
  have card : B.card = 4 := by
    unfold B
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hn i, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have same := Finset.eq_of_subset_of_card_le sub (Nat.le_of_eq (card.trans (hc i).1.symm))
  unfold oct
  split
  · next h => rw [← h,hd]
  · next h =>
      split
      · next hoij => apply Fin.ext; rw [← hoij]; exact h3 i
      · next hoij =>
          have hj : j ∈ B := Finset.mem_erase.mpr ⟨Ne.symm hoij,
            Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩⟩
          rw [← same] at hj
          exact Fin.ext (Finset.mem_filter.mp hj).2

private theorem oct_bounds (K : R)
    (hd : ∀ i, K i i = 0) (hs : ∀ i j, K i j = K j i)
    (hc : ∀ i, (Finset.univ.filter (fun j => (K i j).val = 2)).card = 4 ∧
      (Finset.univ.filter (fun j => (K i j).val = 3)).card = 1) :
    K 0 1 ≠ 0 ∧ (∀ π : Equiv.Perm V, 38 ≤ 2 * orderCost K π) ∧
    (∃ π : Equiv.Perm V, 2 * orderCost K π = 38) := by
  obtain ⟨o,ho,rfl⟩ := matching_of_ranks K hd hs hc
  refine ⟨?_,?_,?_⟩
  · unfold oct
    split
    · next h => exact absurd h (by decide)
    · split <;> decide
  · intro π
    let p : V → V := fun i => π.symm (o (π i))
    have hp : ∀ i, p i ≠ i ∧ p (p i) = i := by
      intro i
      constructor
      · intro eq
        have he := congrArg π eq
        simp only [p,Equiv.apply_symm_apply] at he
        exact (ho (π i)).1 he
      · simp only [p,Equiv.apply_symm_apply,(ho (π i)).2,Equiv.symm_apply_apply]
    have hK : (fun i j => oct o (π i) (π j)) = oct p := by
      funext i j
      simp only [oct,p,π.injective.eq_iff,Equiv.symm_apply_eq]
    have hw := orderCost_comp_perm (oct o) π idOrd
    rw [hK,(last_pair p hp).1] at hw
    change (if p 4 = 5 then 20 else 19) = orderCost (oct o) π at hw
    rw [← hw]
    split <;> decide
  · have ⟨h1,h2⟩ := last_pair o ho
    by_cases h : o 4 = 5
    · exact ⟨altOrd,by rw [h2 h]⟩
    · exact ⟨idOrd,by rw [h1,ite_eq_right h]⟩

-- Compute with a decidable expression for the dual weights. The graph is
-- still the one defined by the ten triangles in Challenge.
private def wt (φ : Fin 7 → V) (i j : V) : Nat :=
  if i = j then 0 else ∑ u : Fin 7, ∑ v : Fin 7,
    if φ u = i ∧ φ v = j then multT'Nat u v else 0

private theorem wt_eq (φ : Fin 7 → V) : blockWeight φ = wt φ := by
  funext i j
  simp only [blockWeight, wt, multT'_eq_multT'Nat]

private def labeling (a b c d e f g : V) (u : Fin 7) : V :=
  match u.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

private def specimen (e : Finset (Fin 7)) : Prop :=
  ∃ (φ : Fin 7 → Fin 6) (b : Fin 6 → Bool) (K : Fin 6 → Fin 6 → Fin 4),
    ValidProfile φ b K ∧ IsExceptionalOctahedron φ b K ∧ ∃ a, fiber φ a = e

private theorem specimen_of (e : Finset (Fin 7)) (φ : Fin 7 → V) (o : V → V)
    (he : e ∈ exceptionalContractedPairs)
    (hf : fiber φ 0 = e)
    (hsize : (fiber φ 0).card = 2 ∧ ∀ i, i ≠ 0 → (fiber φ i).card = 1)
    (hconn : ∀ i, isConnMask (maskOfFinset (fiber φ i)) = true)
    (hd : ∀ i, oct o i i = 0)
    (hs : ∀ i j, oct o i j = oct o j i)
    (ht : ∀ i j k, (oct o i k).val ≤ (oct o i j).val + (oct o j k).val)
    (ha : ∀ i j, 0 < wt φ i j ↔ (oct o i j).val = 2)
    (hw : (∑ i : V, ∑ j : V,
      if i.val < j.val then wt φ i j * (oct o i j).val else 0) = 38)
    (hc : ∀ i, (Finset.univ.filter (fun j => (oct o i j).val = 2)).card = 4 ∧
      (Finset.univ.filter (fun j => (oct o i j).val = 3)).card = 1) :
    specimen e := by
  have hsur : Function.Surjective φ := by
    intro i
    have hpos : 0 < (fiber φ i).card := by
      by_cases hi : i = 0
      · rw [hi,hsize.1]; decide
      · rw [hsize.2 i hi]; decide
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v,(Finset.mem_filter.mp hv).2⟩
  refine ⟨φ,fun _ => false,oct o,?_,?_,0,hf⟩
  · refine ⟨by decide,by decide,
      ⟨hsur,fun i => isConnMask_true_imp_connected _ (hconn i)⟩, fun _ _ => rfl,
      ⟨0,le_of_eq hsize.1.symm,rfl⟩,hd,hs,?_,ht⟩
    intro i j h
    rw [wt_eq] at h
    exact (ha i j).mp h
  · refine ⟨rfl,fun _ => rfl,⟨0,by rw [hf]; exact he,hsize.2⟩,?_,?_,hc⟩
    · unfold interpartWeight
      rw [wt_eq]; exact hw
    · intro i j _
      rw [wt_eq]; exact ha i j

/-- Each of the four contractions occurs. Every exceptional profile has
minimum elementary insertion cost exactly 19. -/
theorem exceptional_sharpness : ExceptionalSharpness := by
  constructor
  · intro n φ b K h he
    obtain ⟨hn,hb,_,_,_,hc⟩ := he
    subst n
    obtain ⟨_,_,_,_,_,hd,hs,_,_⟩ := h
    obtain ⟨hne,lo,hit⟩ := oct_bounds K hd hs hc
    refine ⟨?_,lo,hit⟩
    intro hpr
    have h01 := hpr.2 0 1 (by decide)
    simp only [hb,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at h01
    exact hne (Fin.ext h01)
  · intro e he
    change specimen e
    simp only [exceptionalContractedPairs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · apply specimen_of _ (labeling 0 1 2 3 0 4 5) (six 3 5 4 0 2 1) <;> decide
    · apply specimen_of _ (labeling 1 2 0 0 3 4 5) (six 1 0 5 4 3 2) <;> decide
    · apply specimen_of _ (labeling 1 2 0 3 0 4 5) (six 4 3 5 1 0 2) <;> decide
    · apply specimen_of _ (labeling 1 2 3 0 4 0 5) (six 4 3 5 1 0 2) <;> decide

end CubicCensus

#print axioms CubicCensus.exceptional_sharpness
