import Mm.CubicCensus.Partitions

/-!
Proof of Challenge 2 (`CubicCensusBound`): every valid §3 rank profile `(φ, b, K)`
on `2 ≤ n ≤ 6` connected blocks is either principal, satisfies
`2 * orderCost K π < interpartWeight φ K` for some permutation `π : Equiv.Perm (Fin n)`,
or is one of the four exceptional octahedral profiles.
-/

namespace CubicCensus

/-! ### Permutation decoding and pair-index arithmetic -/

/-- Decode a verified 3-bit-packed ordering `ord` into an `Equiv.Perm (Fin n)`. -/
theorem permOfOrd {n ord : Nat} (hperm : checkOrdPerm n ord = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ t : Fin n, (σ t).val = ordAt ord t.val := by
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
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, fun _ => rfl⟩

theorem pairIdx_symm' (i j : Nat) : pairIdx i j = pairIdx j i := by
  unfold pairIdx
  rw [Nat.min_comm, Nat.max_comm]

theorem pairIdx_inj' {a b c d : Nat} (hab : a < b) (hcd : c < d)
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
    have hmono : ∀ p q : Nat, p ≤ q → p * (p - 1) / 2 ≤ q * (q - 1) / 2 := fun p q hpq =>
      Nat.div_le_div_right (Nat.mul_le_mul hpq (Nat.sub_le_sub_right hpq 1))
    calc
      x * (x - 1) / 2 + x = (x + 1) * x / 2 := hstep x
      _ = (x + 1) * ((x + 1) - 1) / 2 := by rw [Nat.add_sub_cancel]
      _ ≤ y * (y - 1) / 2 := hmono (x + 1) y hxy
  have hbd : b = d := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := htri b d hlt; omega
    · have := htri d b hgt; omega
  subst hbd
  exact ⟨by omega, rfl⟩

theorem pairIdx_lt_15 {a b : Nat} (ha : a < 6) (hb : b < 6) (hne : a ≠ b) :
    pairIdx a b < 15 := by
  have h : ∀ x y : Fin 6, x ≠ y → pairIdx x.val y.val < 15 := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩ (fun heq => hne (congrArg Fin.val heq))

theorem pairIdx_eq_iff {a b i j : Nat} (hne : a ≠ b) (hij : i < j) :
    pairIdx a b = pairIdx i j ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · intro heq
    rcases Nat.lt_or_gt_of_ne hne with hab | hba
    · exact Or.inl (pairIdx_inj' hab hij heq)
    · rw [pairIdx_symm' a b] at heq
      have ⟨h1, h2⟩ := pairIdx_inj' hba hij heq
      exact Or.inr ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pairIdx_symm' _ _

/-! ### Bit-packing helpers for cuts, weights, and domain masks -/

private lemma testBit_one_shiftLeft' (k m : Nat) :
    (1 <<< k).testBit m = true ↔ m = k := by
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hge, h1⟩
    cases hd : m - k with
    | zero => omega
    | succ d => rw [hd, Nat.testBit_succ] at h1; simp at h1
  · rintro rfl; exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩

/-- Pack a boolean cut `b : Fin n → Bool` into a bitmask `< 2 ^ n`. -/
def packCut {n : Nat} (b : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc i => if b i then acc ||| (1 <<< i.val) else acc) 0

private lemma packCut_foldl_lt {n : Nat} (b : Fin n → Bool) (l : List (Fin n)) (acc : Nat)
    (hacc : acc < 2 ^ n) :
    l.foldl (fun a i => if b i then a ||| (1 <<< i.val) else a) acc < 2 ^ n := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hx : b x = true
    · simp only [hx, ↓reduceIte]
      have hsh : (1 <<< x.val) < 2 ^ n := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) x.isLt
      exact Nat.or_lt_two_pow hacc hsh
    · simp [hx, hacc]

theorem packCut_lt {n : Nat} (b : Fin n → Bool) : packCut b < 1 <<< n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact packCut_foldl_lt b (List.finRange n) 0 (Nat.pow_pos (by decide))

private lemma testBit_packCut_aux {n : Nat} (b : Fin n → Bool) (l : List (Fin n)) (acc : Nat)
    (i : Fin n) :
    (l.foldl (fun a x => if b x then a ||| (1 <<< x.val) else a) acc).testBit i.val = true ↔
      acc.testBit i.val = true ∨ (i ∈ l ∧ b i = true) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hx : b x = true
    · simp only [hx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft']
      constructor
      · rintro ((ha | hval) | ⟨hm, hbi⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inl (Fin.ext hval), (Fin.ext hval) ▸ hx⟩
        · exact Or.inr ⟨Or.inr hm, hbi⟩
      · rintro (ha | ⟨rfl | hm, hbi⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hm, hbi⟩
    · simp only [hx]
      constructor
      · rintro (ha | ⟨hm, hbi⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inr hm, hbi⟩
      · rintro (ha | ⟨rfl | hm, hbi⟩)
        · exact Or.inl ha
        · exact absurd hbi hx
        · exact Or.inr ⟨hm, hbi⟩

theorem testBit_packCut {n : Nat} (b : Fin n → Bool) (i : Fin n) :
    (packCut b).testBit i.val = b i := by
  apply Bool.eq_iff_iff.mpr
  unfold packCut
  rw [testBit_packCut_aux]
  simp

theorem packCut_eq_zero_of_false {n : Nat} {b : Fin n → Bool} (h0 : ∀ i, b i = false) :
    packCut b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hb := testBit_packCut b ⟨k, hk⟩
    rw [h0 ⟨k, hk⟩] at hb
    simpa using hb
  · have hlt : packCut b < 2 ^ k := by
      have h1 := packCut_lt b
      rw [Nat.shiftLeft_eq, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    simp [Nat.testBit_lt_two_pow hlt]

private lemma testBit_permCPack_aux (cPack ord : Nat) (flipBit : Bool) (k : Nat) (i : Nat) :
    ((List.range k).foldl
      (fun acc j =>
        let b := cPack.testBit (ordAt ord j)
        let b' := if flipBit then !b else b
        if b' then acc ||| (1 <<< j) else acc)
      0).testBit i = true ↔
      i < k ∧ (if flipBit then !(cPack.testBit (ordAt ord i)) else cPack.testBit (ordAt ord i)) =
        true := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    by_cases hm : (if flipBit then !(cPack.testBit (ordAt ord m))
        else cPack.testBit (ordAt ord m)) = true
    · simp only [hm, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft', ih]
      constructor
      · rintro (⟨hlt, hb⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hlt, hb⟩
        · exact ⟨Nat.lt_succ_self _, hm⟩
      · rintro ⟨hlt, hb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | rfl
        · exact Or.inl ⟨h1, hb⟩
        · exact Or.inr rfl
    · rw [ite_eq_right hm, ih]
      constructor
      · rintro ⟨hlt, hb⟩; exact ⟨Nat.lt_succ_of_lt hlt, hb⟩
      · rintro ⟨hlt, hb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | rfl
        · exact ⟨h1, hb⟩
        · exact absurd hb hm

theorem testBit_permCPack {n cPack ord : Nat} {flipBit : Bool} (i : Fin n) :
    (permCPack n cPack ord flipBit).testBit i.val =
      if flipBit then !(cPack.testBit (ordAt ord i.val)) else cPack.testBit (ordAt ord i.val) := by
  apply Bool.eq_iff_iff.mpr
  unfold permCPack
  rw [testBit_permCPack_aux]
  simp [i.isLt]

private lemma testBit_and_255 (x r : Nat) (hr : r < 8) :
    (x &&& 255).testBit r = x.testBit r := by
  rw [Nat.testBit_and]
  have h255 : (255 : Nat).testBit r = true := by
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  rw [h255, Bool.and_true]

private lemma testBit_and_255_ge (x r : Nat) (hr : 8 ≤ r) :
    (x &&& 255).testBit r = false := by
  rw [Nat.testBit_and]
  have h255 : (255 : Nat).testBit r = false :=
    Nat.testBit_lt_two_pow (by
      have : 256 ≤ 2 ^ r := calc
        256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      omega)
  rw [h255, Bool.and_false]

private lemma testBit_getW (wp i j r : Nat) (hr : r < 8) :
    (getW wp i j).testBit r = wp.testBit (8 * pairIdx i j + r) := by
  unfold getW
  rw [testBit_and_255 _ _ hr, Nat.testBit_shiftRight]

private lemma getW_lt_256 (wp i j : Nat) : getW wp i j < 256 :=
  Nat.and_lt_two_pow _ (by decide : 255 < 2 ^ 8)

private lemma testBit_or_byte_same (acc v k r : Nat) (_hr : r < 8)
    (hacc : acc.testBit (8 * k + r) = false) :
    (acc ||| (v <<< (8 * k))).testBit (8 * k + r) = v.testBit r := by
  rw [Nat.testBit_or, hacc, Bool.false_or, Nat.testBit_shiftLeft]
  have hge : 8 * k ≤ 8 * k + r := Nat.le_add_right _ _
  have hsub : 8 * k + r - 8 * k = r := Nat.add_sub_cancel_left _ _
  simp [hge, hsub]

private lemma testBit_or_byte_ne (acc v k idx r : Nat) (hr : r < 8) (hv : v < 256) (hne : idx ≠ k) :
    (acc ||| (v <<< (8 * k))).testBit (8 * idx + r) = acc.testBit (8 * idx + r) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hlt : idx < k
  · have hnot : ¬ (8 * k ≤ 8 * idx + r) := by omega
    simp [hnot]
  · have hgt : k < idx := by omega
    have hge8 : 8 ≤ 8 * idx + r - 8 * k := by omega
    have hfalse : v.testBit (8 * idx + r - 8 * k) = false :=
      Nat.testBit_lt_two_pow (by
        have : 256 ≤ 2 ^ (8 * idx + r - 8 * k) := calc
          256 = 2 ^ 8 := by decide
          _ ≤ 2 ^ (8 * idx + r - 8 * k) := Nat.pow_le_pow_right (by decide) hge8
        omega)
    simp [hfalse]

private lemma permWPack_inner_preserve (wp ord j k : Nat) (hkj : k ≤ j) (acc : Nat)
    (a b r : Nat) (hab : a < b) (hr : r < 8) (hbj : b = j → k ≤ a) :
    ((List.range k).foldl
      (fun acc2 i => acc2 ||| (getW wp (ordAt ord i) (ordAt ord j) <<< (8 * pairIdx i j)))
      acc).testBit (8 * pairIdx a b + r) = acc.testBit (8 * pairIdx a b + r) := by
  induction k generalizing acc with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hne : pairIdx a b ≠ pairIdx m j := by
      intro heq
      by_cases hbm : b = j
      · have hle : m + 1 ≤ a := hbj hbm
        have ⟨ha, _⟩ := pairIdx_inj' hab (by omega : m < j) heq
        omega
      · have ⟨_, hb2⟩ := pairIdx_inj' hab (by omega : m < j) heq
        exact hbm hb2
    rw [testBit_or_byte_ne _ _ _ _ _ hr (getW_lt_256 _ _ _) hne]
    exact ih (by omega) acc (fun h => Nat.le_of_succ_le (hbj h))

private lemma permWPack_inner_hit (wp ord j k : Nat) (acc : Nat)
    (a r : Nat) (hak : a < k) (hkj : k ≤ j) (hr : r < 8)
    (hacc : acc.testBit (8 * pairIdx a j + r) = false) :
    ((List.range k).foldl
      (fun acc2 i => acc2 ||| (getW wp (ordAt ord i) (ordAt ord j) <<< (8 * pairIdx i j)))
      acc).testBit (8 * pairIdx a j + r) = (getW wp (ordAt ord a) (ordAt ord j)).testBit r := by
  induction k generalizing acc with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases ham : a = m
    · subst ham
      have h0 := permWPack_inner_preserve wp ord j a (by omega) acc a j r (by omega) hr
        (fun _ => Nat.le_refl a)
      rw [hacc] at h0
      exact testBit_or_byte_same _ _ _ _ hr h0
    · have hlt : a < m := by omega
      have hne : pairIdx a j ≠ pairIdx m j := by
        intro heq
        have ⟨h, _⟩ := pairIdx_inj' (by omega : a < j) (by omega : m < j) heq
        exact ham h
      rw [testBit_or_byte_ne _ _ _ _ _ hr (getW_lt_256 _ _ _) hne]
      exact ih acc hlt (by omega) hacc

private lemma permWPack_prefix_zero (wp ord m a b r : Nat) (hab : a < b) (hbm : m ≤ b)
    (hr : r < 8) :
    ((List.range m).foldl
      (fun acc j =>
        (List.range j).foldl
          (fun acc2 i => acc2 ||| (getW wp (ordAt ord i) (ordAt ord j) <<< (8 * pairIdx i j)))
          acc)
      0).testBit (8 * pairIdx a b + r) = false := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [permWPack_inner_preserve wp ord k k (Nat.le_refl k) _ a b r hab hr (fun h => by omega)]
    exact ih (by omega)

theorem getW_permWPack (n wp ord a b : Nat) (hab : a < b) (hbn : b < n) :
    getW (permWPack n wp ord) a b = getW wp (ordAt ord a) (ordAt ord b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 8
  · rw [testBit_getW _ _ _ _ hr]
    unfold permWPack
    induction n with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hbm : b = m
      · subst hbm
        exact permWPack_inner_hit wp ord b b _ a r hab (Nat.le_refl b) hr
          (permWPack_prefix_zero wp ord b a b r hab (Nat.le_refl b) hr)
      · rw [permWPack_inner_preserve wp ord m m (Nat.le_refl m) _ a b r hab hr
          (fun h => absurd h hbm)]
        exact ih (by omega)
  · have hge : 8 ≤ r := Nat.le_of_not_lt hr
    unfold getW
    rw [testBit_and_255_ge _ _ hge, testBit_and_255_ge _ _ hge]

private lemma testBit_and_15' (x r : Nat) (hr : r < 4) :
    (x &&& 15).testBit r = x.testBit r := by
  rw [Nat.testBit_and]
  have h15 : (15 : Nat).testBit r = true := by
    match r with | 0 | 1 | 2 | 3 => decide
  rw [h15, Bool.and_true]

private lemma testBit_and_15_ge' (x r : Nat) (hr : 4 ≤ r) :
    (x &&& 15).testBit r = false := by
  rw [Nat.testBit_and]
  have h15 : (15 : Nat).testBit r = false :=
    Nat.testBit_lt_two_pow (by
      have : 16 ≤ 2 ^ r := calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      omega)
  rw [h15, Bool.and_false]

private lemma testBit_setMaskIdx_same' (masks idx m r : Nat) (hr : r < 4) :
    (setMaskIdx masks idx m).testBit (4 * idx + r) = m.testBit r := by
  unfold setMaskIdx
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  have hge : 4 * idx ≤ 4 * idx + r := Nat.le_add_right _ _
  have hsub : 4 * idx + r - 4 * idx = r := Nat.add_sub_cancel_left _ _
  simp only [hge, decide_true, Bool.true_and, hsub, Nat.testBit_xor,
    testBit_and_15' _ _ hr, Nat.testBit_shiftRight]
  cases masks.testBit (4 * idx + r) <;> cases m.testBit r <;> decide

private lemma testBit_setMaskIdx_ne' (masks idx k m r : Nat) (hr : r < 4) (hne : k ≠ idx) :
    (setMaskIdx masks idx m).testBit (4 * k + r) = masks.testBit (4 * k + r) := by
  unfold setMaskIdx
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hlt : k < idx
  · have hnot : ¬ (4 * idx ≤ 4 * k + r) := by omega
    simp [hnot]
  · have hgt : idx < k := by omega
    have hge4 : 4 ≤ 4 * k + r - 4 * idx := by omega
    rw [Nat.testBit_xor, testBit_and_15_ge' _ _ hge4, testBit_and_15_ge' _ _ hge4]
    simp

private lemma permDomMask_inner_preserve (domMask ord j k : Nat) (hkj : k ≤ j) (acc : Nat)
    (a b : Nat) (hab : a < b) (hbj : b = j → k ≤ a) :
    getMask
      ((List.range k).foldl
        (fun acc2 i => setMaskIdx acc2 (pairIdx i j) (getMask domMask (ordAt ord i) (ordAt ord j)))
        acc) a b = getMask acc a b := by
  induction k generalizing acc with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hne : pairIdx a b ≠ pairIdx m j := by
      intro heq
      by_cases hbm : b = j
      · have hle : m + 1 ≤ a := hbj hbm
        have ⟨ha, _⟩ := pairIdx_inj' hab (by omega : m < j) heq; omega
      · have ⟨_, hb2⟩ := pairIdx_inj' hab (by omega : m < j) heq; exact hbm hb2
    rw [← ih (by omega) acc (fun h => Nat.le_of_succ_le (hbj h))]
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 4
    · unfold getMask
      rw [testBit_and_15' _ _ hr, testBit_and_15' _ _ hr, Nat.testBit_shiftRight,
        Nat.testBit_shiftRight, testBit_setMaskIdx_ne' _ _ _ _ _ hr hne]
    · unfold getMask
      rw [testBit_and_15_ge' _ _ (Nat.le_of_not_lt hr),
        testBit_and_15_ge' _ _ (Nat.le_of_not_lt hr)]

private lemma permDomMask_inner_hit (domMask ord j k : Nat) (acc : Nat)
    (a : Nat) (hak : a < k) (hkj : k ≤ j) :
    getMask
      ((List.range k).foldl
        (fun acc2 i => setMaskIdx acc2 (pairIdx i j) (getMask domMask (ordAt ord i) (ordAt ord j)))
        acc) a j = getMask domMask (ordAt ord a) (ordAt ord j) := by
  induction k generalizing acc with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases ham : a = m
    · subst ham
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r < 4
      · unfold getMask
        rw [testBit_and_15' _ _ hr, Nat.testBit_shiftRight, testBit_setMaskIdx_same' _ _ _ _ hr]
      · unfold getMask
        rw [testBit_and_15_ge' _ _ (Nat.le_of_not_lt hr),
          testBit_and_15_ge' _ _ (Nat.le_of_not_lt hr)]
    · have hne : pairIdx a j ≠ pairIdx m j := by
        intro heq
        have ⟨h, _⟩ := pairIdx_inj' (by omega : a < j) (by omega : m < j) heq; exact ham h
      rw [← ih acc (by omega) (by omega)]
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r < 4
      · unfold getMask
        rw [testBit_and_15' _ _ hr, testBit_and_15' _ _ hr, Nat.testBit_shiftRight,
          Nat.testBit_shiftRight, testBit_setMaskIdx_ne' _ _ _ _ _ hr hne]
      · unfold getMask
        rw [testBit_and_15_ge' _ _ (Nat.le_of_not_lt hr),
          testBit_and_15_ge' _ _ (Nat.le_of_not_lt hr)]

theorem getMask_permDomMask (n domMask ord a b : Nat) (hab : a < b) (hbn : b < n) :
    getMask (permDomMask n domMask ord) a b = getMask domMask (ordAt ord a) (ordAt ord b) := by
  unfold permDomMask
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hbm : b = m
    · subst hbm
      exact permDomMask_inner_hit domMask ord b b _ a hab (Nat.le_refl b)
    · rw [permDomMask_inner_preserve domMask ord m m (Nat.le_refl m) _ a b hab
        (fun h => absurd h hbm)]
      exact ih (by omega)

/-! ### Bridge between RGS combinators and Challenge definitions -/

private lemma rgsBlockMask_lt (r : List Nat) (b : Nat) : rgsBlockMask r b < 128 := by
  unfold rgsBlockMask
  have haux : ∀ (l : List Nat) (acc : Nat), acc < 128 → (∀ u ∈ l, u < 7) →
      l.foldl (fun a u => if r.getD u 7 == b then a ||| (1 <<< u) else a) acc < 128 := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons u us ih =>
      intro acc hacc hall
      simp only [List.foldl_cons]
      apply ih _ _ (fun x hx => hall x (List.mem_cons_of_mem u hx))
      split
      · have hu : u < 7 := hall u (List.mem_cons_self ..)
        have hsh : (1 <<< u) < 2 ^ 7 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hu
        exact Nat.or_lt_two_pow hacc hsh
      · exact hacc
  exact haux (List.range 7) 0 (by decide) (fun u hu => List.mem_range.mp hu)

theorem maskOfFinset_fiber_eq_rgsBlockMask {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n}
    (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7) (i : Fin n) :
    maskOfFinset (fiber φ i) = rgsBlockMask r i.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · let u : Fin 7 := ⟨k, hk⟩
    rw [show k = u.val from rfl, testBit_maskOfFinset, testBit_rgsBlockMask]
    simp [fiber, Fin.ext_iff, hφ u]
  · have hge : 7 ≤ k := Nat.le_of_not_lt hk
    have hpow : 128 ≤ 2 ^ k := calc
      128 = 2 ^ 7 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskOfFinset_lt _) hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rgsBlockMask_lt r i.val) hpow)]

theorem card_eq_pop7 (S : Finset (Fin 7)) : S.card = pop7 (maskOfFinset S) := by
  have h1 : S.card = ∑ u : Fin 7, if u ∈ S then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [h1]
  unfold pop7
  have hbit : ∀ u : Fin 7, (maskOfFinset S).testBit u.val = true ↔ u ∈ S := fun u => by
    rw [testBit_maskOfFinset]; simp
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
  have h0 := hbit 0; have h1' := hbit 1; have h2 := hbit 2; have h3 := hbit 3
  have h4 := hbit 4; have h5 := hbit 5; have h6 := hbit 6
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

theorem card_fiber_eq_pop7 {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n}
    (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7) (i : Fin n) :
    (fiber φ i).card = pop7 (rgsBlockMask r i.val) := by
  rw [card_eq_pop7, maskOfFinset_fiber_eq_rgsBlockMask hφ i]

theorem rgsAllConn_iff {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n}
    (hn : rgsNumBlocks r = n) (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7) :
    rgsAllConn r = true ↔ ∀ i : Fin n, ConnectedInT (fiber φ i) := by
  unfold rgsAllConn
  rw [hn, List.all_eq_true]
  constructor
  · intro h i
    have hi := h i.val (List.mem_range.mpr i.isLt)
    rw [← maskOfFinset_fiber_eq_rgsBlockMask hφ i] at hi
    exact (isConnMask_iff_connected (fiber φ i)).mp hi
  · intro h b hb
    let i : Fin n := ⟨b, List.mem_range.mp hb⟩
    rw [show b = i.val from rfl, ← maskOfFinset_fiber_eq_rgsBlockMask hφ i]
    exact (isConnMask_iff_connected (fiber φ i)).mpr (h i)

theorem rgsIsSmall_iff {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n}
    (hn : rgsNumBlocks r = n) (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7) :
    rgsIsSmall r = true ↔ IsSmall φ := by
  unfold rgsIsSmall IsSmall
  rw [hn]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro (h4 | ⟨h5, hall⟩)
    · exact Or.inl h4
    · refine Or.inr ⟨h5, fun i => ?_⟩
      rw [card_fiber_eq_pop7 hφ i]
      exact hall i.val i.isLt
  · rintro (h4 | ⟨h5, hall⟩)
    · exact Or.inl h4
    · refine Or.inr ⟨h5, fun b hb => ?_⟩
      let i : Fin n := ⟨b, hb⟩
      rw [show b = i.val from rfl, ← card_fiber_eq_pop7 hφ i]
      exact hall i

theorem rgsAnchorIdx_lt (r : List Nat) (hpos : 0 < rgsNumBlocks r) :
    rgsAnchorIdx r < rgsNumBlocks r := by
  unfold rgsAnchorIdx
  have haux : ∀ (l : List Nat) (best : Nat), best < rgsNumBlocks r →
      (∀ i ∈ l, i < rgsNumBlocks r) →
      l.foldl
        (fun b i =>
          let mb := rgsBlockMask r b
          let mi := rgsBlockMask r i
          let cb := pop7 mb
          let ci := pop7 mi
          if ci > cb || (ci == cb && lowestBit7 mi < lowestBit7 mb) then i else b)
        best < rgsNumBlocks r := by
    intro l
    induction l with
    | nil => intro best hbest _; exact hbest
    | cons i is ih =>
      intro best hbest hall
      simp only [List.foldl_cons]
      apply ih _ _ (fun x hx => hall x (List.mem_cons_of_mem i hx))
      split
      · exact hall i (List.mem_cons_self ..)
      · exact hbest
  exact haux (List.range (rgsNumBlocks r)) 0 hpos (fun i hi => List.mem_range.mp hi)

private lemma testBit_rgsNonSingleMask (r : List Nat) (k : Nat) :
    (rgsNonSingleMask r).testBit k = true ↔
      k < rgsNumBlocks r ∧ 1 < pop7 (rgsBlockMask r k) := by
  unfold rgsNonSingleMask
  have haux : ∀ m : Nat,
      ((List.range m).foldl
        (fun acc i => if 1 < pop7 (rgsBlockMask r i) then acc ||| (1 <<< i) else acc)
        0).testBit k = true ↔ k < m ∧ 1 < pop7 (rgsBlockMask r k) := by
    intro m
    induction m with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases ht : 1 < pop7 (rgsBlockMask r t)
      · simp only [ht, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft', ih]
        constructor
        · rintro (⟨hlt, hp⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
          · exact ⟨Nat.lt_succ_self _, ht⟩
        · rintro ⟨hlt, hp⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | rfl
          · exact Or.inl ⟨h1, hp⟩
          · exact Or.inr rfl
      · simp only [ht, ↓reduceIte, ih]
        constructor
        · rintro ⟨hlt, hp⟩; exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
        · rintro ⟨hlt, hp⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | rfl
          · exact ⟨h1, hp⟩
          · exact absurd hp ht
  exact haux (rgsNumBlocks r)

theorem rgsCanPrinc_iff {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n} {b : Fin n → Bool}
    {cPack : Nat} (hn : rgsNumBlocks r = n) (hsurj : Function.Surjective φ)
    (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7)
    (hb : ∀ i : Fin n, b i = cPack.testBit i.val) :
    rgsCanPrinc r cPack = true ↔ ∀ i : Fin n, b i = true → (fiber φ i).card = 1 := by
  unfold rgsCanPrinc
  rw [beq_iff_eq]
  constructor
  · intro h0 i hbi
    have hpos : 0 < (fiber φ i).card := by
      rcases hsurj i with ⟨u, hu⟩
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have hnot : ¬ (1 < (fiber φ i).card) := by
      intro hgt
      have hbit1 : cPack.testBit i.val = true := by rw [← hb i]; exact hbi
      have hbit2 : (rgsNonSingleMask r).testBit i.val = true := by
        rw [testBit_rgsNonSingleMask, hn, ← card_fiber_eq_pop7 hφ i]
        exact ⟨i.isLt, hgt⟩
      have htest := congrArg (fun x => x.testBit i.val) h0
      rw [Nat.testBit_and, hbit1, hbit2] at htest
      simp at htest
    omega
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hc : cPack.testBit k
    · simp
    · cases hns : (rgsNonSingleMask r).testBit k
      · simp
      · exfalso
        have ⟨hk, hgt⟩ := (testBit_rgsNonSingleMask r k).mp hns
        let i : Fin n := ⟨k, by omega⟩
        have hbi : b i = true := by rw [hb i]; exact hc
        have h1 := hall i hbi
        rw [card_fiber_eq_pop7 hφ i] at h1
        change pop7 (rgsBlockMask r k) = 1 at h1
        omega

theorem rgsIsExcepPair_imp {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n}
    (hn : rgsNumBlocks r = n) (hsurj : Function.Surjective φ)
    (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7)
    (hex : rgsIsExcepPair r = true) :
    n = 6 ∧
    ∃ a : Fin n, fiber φ a ∈ exceptionalContractedPairs ∧
      ∀ j : Fin n, j ≠ a → (fiber φ j).card = 1 := by
  unfold rgsIsExcepPair at hex
  rw [hn, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hex
  rcases hex with ⟨rfl, b, hb, hm⟩
  have hb6 : b < 6 := List.mem_range.mp hb
  let a : Fin 6 := ⟨b, hb6⟩
  have hmem_ex : fiber φ a ∈ exceptionalContractedPairs ∧ (fiber φ a).card = 2 := by
    have hmf := maskOfFinset_fiber_eq_rgsBlockMask hφ a
    have hfib : fiber φ a = finsetOfMask (rgsBlockMask r a.val) := by
      rw [← hmf, finsetOfMask_maskOfFinset]
    rw [hfib]
    simp only [Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with ((h | h) | h) | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
  refine ⟨rfl, a, hmem_ex.1, ?_⟩
  have hsum : (∑ j : Fin 6, (fiber φ j).card) = 7 := by
    have hbi : Finset.univ.biUnion (fiber φ) = (Finset.univ : Finset (Fin 7)) := by
      ext u; simp [fiber]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) (fiber φ) := by
      intro x _ y _ hxy
      apply Finset.disjoint_left.mpr
      intro u hux huy
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hux huy
      exact hxy (hux.symm.trans huy)
    have hc := Finset.card_biUnion hdisj
    rw [hbi, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hge1 : ∀ j : Fin 6, 1 ≤ (fiber φ j).card := fun j => by
    rcases hsurj j with ⟨u, hu⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  intro j hj
  have hsub : (∑ i : Fin 6, ((fiber φ i).card - 1)) = 1 := by
    have h1 : (∑ i : Fin 6, ((fiber φ i).card - 1 + 1)) = 7 := by
      refine Eq.trans ?_ hsum
      apply Finset.sum_congr rfl
      intro i _
      have := hge1 i; omega
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hsplit : ((fiber φ a).card - 1) + ((fiber φ j).card - 1) ≤
      ∑ i : Fin 6, ((fiber φ i).card - 1) := by
    have hpair : ({a, j} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i => (fiber φ i).card - 1) hpair
    rw [Finset.sum_pair (Ne.symm hj)] at hle
    exact hle
  have hja := hge1 j
  omega

/-! ### `rgsWPack` matches `blockWeight` -/

private def edgeListT' : List (Fin 7 × Fin 7 × Nat) :=
  [(0, 1, 2), (0, 4, 2), (0, 5, 1), (0, 6, 1),
   (1, 2, 1), (1, 3, 1), (1, 4, 1), (1, 5, 1),
   (2, 3, 2), (2, 4, 2), (2, 6, 1),
   (3, 5, 2), (3, 6, 1),
   (4, 6, 1),
   (5, 6, 2)]

private lemma multT'Nat_eq_edgeList (u v : Fin 7) :
    multT'Nat u v =
      edgeListT'.foldl
        (fun s e => if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then s + e.2.2 else s)
        0 := by
  revert u v; decide

private lemma radix256_extract :
    ∀ (m : Nat) (c : Fin m → Nat), (∀ k, c k < 256) → ∀ idx : Fin m,
      (∑ k : Fin m, c k * 256 ^ k.val) / 256 ^ idx.val % 256 = c idx
  | 0, _, _, idx => idx.elim0
  | m + 1, c, hc, idx => by
    rw [Fin.sum_univ_succ]
    have hpow : ∀ k : Fin m, c k.succ * 256 ^ (k.val + 1) = 256 * (c k.succ * 256 ^ k.val) := by
      intro k; rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 256]
    have hsum : (∑ k : Fin m, c k.succ * 256 ^ k.succ.val) =
        256 * ∑ k : Fin m, c k.succ * 256 ^ k.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => hpow k)
    simp only [Fin.val_zero, Nat.pow_zero, Nat.mul_one]
    rw [hsum]
    cases idx using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hc 0)
    | succ j =>
      simp only [Fin.val_succ, Nat.pow_succ, Nat.mul_comm (256 ^ j.val) 256]
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : (c 0 + 256 * ∑ k : Fin m, c k.succ * 256 ^ k.val) / 256 =
          ∑ k : Fin m, c k.succ * 256 ^ k.val := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hc 0), Nat.zero_add]
      rw [hdiv]
      exact radix256_extract m (fun k => c k.succ) (fun k => hc k.succ) j

private lemma getW_radix256 (c : Fin 15 → Nat) (hc : ∀ k, c k < 256) (idx : Fin 15) :
    ((∑ k : Fin 15, c k * 256 ^ k.val) >>> (8 * idx.val)) &&& 255 = c idx := by
  have h255 : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact radix256_extract 15 c hc idx

private lemma foldl_add_init {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private lemma edgeList_pack_eq_sum {n : Nat} (hn6 : n ≤ 6) (φ : Fin 7 → Fin n)
    (es : List (Fin 7 × Fin 7 × Nat)) :
    es.foldl
      (fun acc e =>
        acc + if φ e.1 = φ e.2.1 then 0
          else e.2.2 * 256 ^ pairIdx (φ e.1).val (φ e.2.1).val) 0 =
    ∑ k : Fin 15,
      (es.foldl
        (fun s e =>
          s + if φ e.1 ≠ φ e.2.1 ∧ pairIdx (φ e.1).val (φ e.2.1).val = k.val
            then e.2.2 else 0) 0) * 256 ^ k.val := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init, ih]
    have hrhs : ∀ k : Fin 15,
        (rest.foldl
          (fun s e' =>
            s + if φ e'.1 ≠ φ e'.2.1 ∧ pairIdx (φ e'.1).val (φ e'.2.1).val = k.val
              then e'.2.2 else 0)
          (if φ e.1 ≠ φ e.2.1 ∧ pairIdx (φ e.1).val (φ e.2.1).val = k.val then e.2.2 else 0)) *
          256 ^ k.val =
        (if φ e.1 ≠ φ e.2.1 ∧ pairIdx (φ e.1).val (φ e.2.1).val = k.val
          then e.2.2 * 256 ^ k.val else 0) +
        (rest.foldl
          (fun s e' =>
            s + if φ e'.1 ≠ φ e'.2.1 ∧ pairIdx (φ e'.1).val (φ e'.2.1).val = k.val
              then e'.2.2 else 0) 0) * 256 ^ k.val := by
      intro k
      rw [foldl_add_init, Nat.add_mul]
      by_cases hc : φ e.1 ≠ φ e.2.1 ∧ pairIdx (φ e.1).val (φ e.2.1).val = k.val <;> simp [hc]
    simp_rw [hrhs, Finset.sum_add_distrib]
    congr 1
    by_cases heq : φ e.1 = φ e.2.1
    · simp [heq]
    · simp only [heq, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      have hlt : pairIdx (φ e.1).val (φ e.2.1).val < 15 :=
        pairIdx_lt_15 (by omega) (by omega) (fun h => heq (Fin.ext h))
      let k0 : Fin 15 := ⟨pairIdx (φ e.1).val (φ e.2.1).val, hlt⟩
      rw [Finset.sum_eq_single k0]
      · simp [k0]
      · intro k _ hne
        have hval : pairIdx (φ e.1).val (φ e.2.1).val ≠ k.val := fun h => hne (Fin.ext h.symm)
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ k0) h

private lemma edgeList_foldl_le_total {α : Type*} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun s x => s + f x) 0 ≤ l.foldl (fun s x => s + g x) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init xs f (f x), foldl_add_init xs g (g x)]
    exact Nat.add_le_add (hle x (List.mem_cons_self ..))
      (ih (fun y hy => hle y (List.mem_cons_of_mem x hy)))

private lemma rgsWPack_eq_edgeList_foldl {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n}
    (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7) :
    rgsWPack r =
      edgeListT'.foldl
        (fun acc e =>
          acc + if φ e.1 = φ e.2.1 then 0
            else e.2.2 * 256 ^ pairIdx (φ e.1).val (φ e.2.1).val)
        0 := by
  have hstep (acc a b w : Nat) :
      (if a == b then acc else acc + (w <<< (8 * pairIdx a b))) =
      acc + (if a = b then 0 else w * 256 ^ pairIdx a b) := by
    by_cases he : a = b
    · simp [he]
    · simp only [beq_iff_eq, he, ↓reduceIte, Nat.shiftLeft_eq, Nat.pow_mul]
  unfold rgsWPack edgeListT'
  simp only [List.foldl_cons, List.foldl_nil, Fin.ext_iff, hφ, hstep]
  rfl


theorem getW_rgsWPack_eq_blockWeight {n : Nat} {r : List Nat} {φ : Fin 7 → Fin n}
    (hn6 : n ≤ 6) (hφ : ∀ u : Fin 7, (φ u).val = r.getD u.val 7)
    {i j : Fin n} (hij : i.val < j.val) :
    blockWeight φ i j = getW (rgsWPack r) i.val j.val := by
  let c : Fin 15 → Nat := fun k =>
    edgeListT'.foldl
      (fun s e =>
        s + if φ e.1 ≠ φ e.2.1 ∧ pairIdx (φ e.1).val (φ e.2.1).val = k.val then e.2.2 else 0) 0
  have hc_lt : ∀ k : Fin 15, c k < 256 := fun k => by
    have hle : c k ≤ edgeListT'.foldl (fun s e => s + e.2.2) 0 :=
      edgeList_foldl_le_total edgeListT' _ _ (fun e _ => by split <;> omega)
    have htot : edgeListT'.foldl (fun s e => s + e.2.2) 0 = 21 := by decide
    omega
  have hlt15 : pairIdx i.val j.val < 15 := pairIdx_lt_15 (by omega) (by omega) (Nat.ne_of_lt hij)
  have hget : getW (rgsWPack r) i.val j.val = c ⟨pairIdx i.val j.val, hlt15⟩ := by
    unfold getW
    rw [rgsWPack_eq_edgeList_foldl hφ, edgeList_pack_eq_sum hn6 φ edgeListT']
    exact getW_radix256 c hc_lt ⟨pairIdx i.val j.val, hlt15⟩
  rw [hget]
  have hne : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
  unfold blockWeight
  simp only [hne, ↓reduceIte]
  have hbw :
      (∑ u : Fin 7, ∑ v : Fin 7, if φ u = i ∧ φ v = j then multT' u v else 0) =
      edgeListT'.foldl
        (fun s e => s + if (φ e.1 = i ∧ φ e.2.1 = j) ∨ (φ e.1 = j ∧ φ e.2.1 = i)
          then e.2.2 else 0) 0 := by
    have hsum_fold : ∀ (es : List (Fin 7 × Fin 7 × Nat)),
        (∀ e ∈ es, e.1 ≠ e.2.1) →
        (∑ u : Fin 7, ∑ v : Fin 7,
          if φ u = i ∧ φ v = j then
            es.foldl (fun s e =>
              s + if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then e.2.2 else 0) 0
          else 0) =
        es.foldl
          (fun s e => s + if (φ e.1 = i ∧ φ e.2.1 = j) ∨ (φ e.1 = j ∧ φ e.2.1 = i)
            then e.2.2 else 0) 0 := by
      intro es hdist
      induction es with
      | nil => simp
      | cons e rest ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        have hstep1 : ∀ u v : Fin 7,
            (if φ u = i ∧ φ v = j then
              rest.foldl (fun s e' =>
                s + if (e'.1 = u ∧ e'.2.1 = v) ∨ (e'.1 = v ∧ e'.2.1 = u) then e'.2.2 else 0)
                (if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then e.2.2 else 0)
             else 0) =
            (if φ u = i ∧ φ v = j then
              (if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then e.2.2 else 0)
             else 0) +
            (if φ u = i ∧ φ v = j then
              rest.foldl (fun s e' =>
                s + if (e'.1 = u ∧ e'.2.1 = v) ∨ (e'.1 = v ∧ e'.2.1 = u) then e'.2.2 else 0) 0
             else 0) := by
          intro u v
          by_cases huv : φ u = i ∧ φ v = j
          · simp only [huv]; exact foldl_add_init rest _ _
          · simp [huv]
        simp_rw [hstep1, Finset.sum_add_distrib]
        rw [ih (fun x hx => hdist x (List.mem_cons_of_mem e hx)), foldl_add_init]
        have he_ne : e.1 ≠ e.2.1 := hdist e (List.mem_cons_self ..)
        have hsplit : ∀ u v : Fin 7,
            (if φ u = i ∧ φ v = j then
              (if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then e.2.2 else 0)
             else 0) =
            (if u = e.1 ∧ v = e.2.1 ∧ φ e.1 = i ∧ φ e.2.1 = j then e.2.2 else 0) +
            (if u = e.2.1 ∧ v = e.1 ∧ φ e.2.1 = i ∧ φ e.1 = j then e.2.2 else 0) := by
          intro u v
          by_cases h1 : u = e.1 ∧ v = e.2.1
          · rcases h1 with ⟨rfl,rfl⟩
            simp [he_ne]
          by_cases h2 : u = e.2.1 ∧ v = e.1
          · rcases h2 with ⟨rfl,rfl⟩
            simp [Ne.symm he_ne]
          have hnot : ¬ ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact h1 ⟨rfl, rfl⟩
            · exact h2 ⟨rfl, rfl⟩
          have off1 : ¬ (u = e.1 ∧ v = e.2.1 ∧ φ e.1 = i ∧ φ e.2.1 = j) :=
            fun h => h1 ⟨h.1,h.2.1⟩
          have off2 : ¬ (u = e.2.1 ∧ v = e.1 ∧ φ e.2.1 = i ∧ φ e.1 = j) :=
            fun h => h2 ⟨h.1,h.2.1⟩
          simp only [ite_eq_right off1, ite_eq_right off2, ite_eq_right hnot,
            ite_self, Nat.add_zero]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hA : (∑ u : Fin 7, ∑ v : Fin 7,
            if u = e.1 ∧ v = e.2.1 ∧ φ e.1 = i ∧ φ e.2.1 = j then e.2.2 else 0) =
            if φ e.1 = i ∧ φ e.2.1 = j then e.2.2 else 0 := by
          rw [Finset.sum_eq_single e.1]
          · rw [Finset.sum_eq_single e.2.1]
            · simp
            · intro v _ hv; simp [hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB : (∑ u : Fin 7, ∑ v : Fin 7,
            if u = e.2.1 ∧ v = e.1 ∧ φ e.2.1 = i ∧ φ e.1 = j then e.2.2 else 0) =
            if φ e.2.1 = i ∧ φ e.1 = j then e.2.2 else 0 := by
          rw [Finset.sum_eq_single e.2.1]
          · rw [Finset.sum_eq_single e.1]
            · simp
            · intro v _ hv; simp [hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hA, hB]
        have hfold := (foldl_add_init rest
          (fun x => if (φ x.1 = i ∧ φ x.2.1 = j) ∨ (φ x.1 = j ∧ φ x.2.1 = i)
             then x.2.2 else 0) e.2.2).symm
        by_cases ha : φ e.1 = i ∧ φ e.2.1 = j
        · simpa [ha.1, ha.2, Ne.symm hne] using hfold
        · by_cases hb : φ e.2.1 = i ∧ φ e.1 = j
          · simpa [hb.1, hb.2, Ne.symm hne] using hfold
          · have hb' : ¬ (φ e.1 = j ∧ φ e.2.1 = i) := fun h => hb ⟨h.2, h.1⟩
            simp [ha, hb, hb']
    have hrew :
        (∑ u : Fin 7, ∑ v : Fin 7, if φ u = i ∧ φ v = j then multT' u v else 0) =
        ∑ u : Fin 7, ∑ v : Fin 7,
          if φ u = i ∧ φ v = j then
            edgeListT'.foldl (fun s e =>
              s + if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then e.2.2 else 0) 0
          else 0 := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      by_cases huv : φ u = i ∧ φ v = j
      · simp only [huv, multT'_eq_multT'Nat, multT'Nat_eq_edgeList]
        have hfold_eq : ∀ (es : List (Fin 7 × Fin 7 × Nat)) (acc : Nat),
            es.foldl (fun s e => if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)
              then s + e.2.2 else s) acc =
            es.foldl (fun s e =>
              s + if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then e.2.2 else 0) acc := by
          intro es; induction es with
          | nil => intro _; rfl
          | cons e rest ih =>
            intro acc; simp only [List.foldl_cons]
            by_cases hc : (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) <;> simp [hc, ih]
        exact hfold_eq edgeListT' 0
      · simp [huv]
    rw [hrew]
    exact hsum_fold edgeListT' (by decide)
  rw [hbw]
  dsimp only [c]
  have hcond : ∀ e : Fin 7 × Fin 7 × Nat,
      ((φ e.1 = i ∧ φ e.2.1 = j) ∨ (φ e.1 = j ∧ φ e.2.1 = i)) ↔
      (φ e.1 ≠ φ e.2.1 ∧ pairIdx (φ e.1).val (φ e.2.1).val = pairIdx i.val j.val) := by
    intro e
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1, h2]; exact ⟨hne, rfl⟩
      · rw [h1, h2]; exact ⟨Ne.symm hne, pairIdx_symm' j.val i.val⟩
    · rintro ⟨hneq, hpi⟩
      have hval_ne : (φ e.1).val ≠ (φ e.2.1).val := fun h => hneq (Fin.ext h)
      rcases (pairIdx_eq_iff hval_ne hij).mp hpi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  have hfold_congr : ∀ (es : List (Fin 7 × Fin 7 × Nat)) (acc : Nat),
      es.foldl (fun s e => s + if (φ e.1 = i ∧ φ e.2.1 = j) ∨ (φ e.1 = j ∧ φ e.2.1 = i)
        then e.2.2 else 0) acc =
      es.foldl (fun s e => s + if φ e.1 ≠ φ e.2.1 ∧
        pairIdx (φ e.1).val (φ e.2.1).val = pairIdx i.val j.val then e.2.2 else 0) acc := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro acc; simp only [List.foldl_cons, hcond e]; exact ih _
  exact hfold_congr edgeListT' 0

/-! ### Permutation transport lemmas for Challenge definitions -/

theorem fiber_comp_perm {n : Nat} (φ : Fin 7 → Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    fiber (fun u => σ.symm (φ u)) i = fiber φ (σ i) := by
  ext u
  simp [fiber, Equiv.symm_apply_eq]

theorem blockWeight_symm {n : Nat} (φ : Fin 7 → Fin n) (i j : Fin n) :
    blockWeight φ i j = blockWeight φ j i := by
  unfold blockWeight
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : φ u = j ∧ φ v = i
    · simp [h.1, h.2, multT'_symm]
    · have h' : ¬ (φ v = i ∧ φ u = j) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']

theorem blockWeight_comp_perm {n : Nat} (φ : Fin 7 → Fin n) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    blockWeight (fun u => σ.symm (φ u)) i j = blockWeight φ (σ i) (σ j) := by
  unfold blockWeight
  by_cases hij : i = j
  · subst hij; simp
  · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
    simp only [hij, hne, ↓reduceIte]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    simp [Equiv.symm_apply_eq]

theorem two_mul_interpartWeight {n : Nat} (φ : Fin 7 → Fin n)
    {K : Fin n → Fin n → Fin 4} (hsym : ∀ i j, K i j = K j i) :
    2 * interpartWeight φ K =
      ∑ i : Fin n, ∑ j : Fin n, blockWeight φ i j * (K i j).val := by
  have hsplit : ∀ i j : Fin n,
      blockWeight φ i j * (K i j).val =
      (if i.val < j.val then blockWeight φ i j * (K i j).val else 0) +
      (if j.val < i.val then blockWeight φ i j * (K i j).val else 0) := by
    intro i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hnot : ¬ j.val < i.val := by omega
      simp [hlt, hnot]
    · have hij : i = j := Fin.ext heq
      subst hij; simp [blockWeight]
    · have hnot : ¬ i.val < j.val := by omega
      simp [hgt, hnot]
  have hrev :
      (∑ i : Fin n, ∑ j : Fin n, if j.val < i.val then blockWeight φ i j * (K i j).val else 0) =
      interpartWeight φ K := by
    rw [Finset.sum_comm]
    unfold interpartWeight
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [blockWeight_symm φ j i, hsym j i]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, blockWeight φ i j * (K i j).val) =
      interpartWeight φ K + interpartWeight φ K := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [hsplit i j]
    simp only [Finset.sum_add_distrib]
    rw [hrev]; rfl
  omega

theorem interpartWeight_comp_perm {n : Nat} (φ : Fin 7 → Fin n)
    {K : Fin n → Fin n → Fin 4} (hsym : ∀ i j, K i j = K j i) (σ : Equiv.Perm (Fin n)) :
    interpartWeight (fun u => σ.symm (φ u)) (fun i j => K (σ i) (σ j)) = interpartWeight φ K := by
  have hsym' : ∀ i j, K (σ i) (σ j) = K (σ j) (σ i) := fun i j => hsym (σ i) (σ j)
  have h1 := two_mul_interpartWeight (fun u => σ.symm (φ u)) hsym'
  have h2 := two_mul_interpartWeight φ hsym
  have h3 :
      (∑ i : Fin n, ∑ j : Fin n,
        blockWeight (fun u => σ.symm (φ u)) i j * (K (σ i) (σ j)).val) =
      ∑ i : Fin n, ∑ j : Fin n, blockWeight φ i j * (K i j).val := by
    simp_rw [blockWeight_comp_perm]
    rw [Equiv.sum_comp σ (fun i => ∑ j : Fin n, blockWeight φ i (σ j) * (K i (σ j)).val)]
    apply Finset.sum_congr rfl; intro i _
    exact Equiv.sum_comp σ (fun j => blockWeight φ i j * (K i j).val)
  omega

private lemma dedupParentsAux_map_perm {n : Nat} (K : Fin n → Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (seen B : List (Fin n)) :
    (dedupParentsAux (fun i j => K (σ i) (σ j)) seen B).map σ =
      dedupParentsAux K (seen.map σ) (B.map σ) := by
  induction B generalizing seen with
  | nil => simp [dedupParentsAux]
  | cons u rest ih =>
    simp only [dedupParentsAux, List.map_cons, List.any_map, Function.comp_def]
    split
    · exact ih seen
    · exact ih (u :: seen)

theorem stepCost_comp_perm {n : Nat} (K : Fin n → Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) (B : List (Fin n)) :
    stepCost (fun i j => K (σ i) (σ j)) x B = stepCost K (σ x) (B.map σ) := by
  unfold stepCost dedupParents
  dsimp only
  have hd := dedupParentsAux_map_perm K σ [] B
  simp only [List.map_nil] at hd
  rw [← hd]
  set B' := dedupParentsAux (fun i j => K (σ i) (σ j)) [] B
  simp only [List.any_map]
  have h0 : (B'.any ((fun u => (K (σ x) u).val == 0) ∘ ⇑σ)) =
      (B'.any (fun u => (K (σ x) (σ u)).val == 0)) := rfl
  rw [h0]
  split
  · rfl
  · have ht : (B'.map σ).filter (fun u => (K (σ x) u).val == 1) =
        (B'.filter (fun u => (K (σ x) (σ u)).val == 1)).map σ := by
      rw [List.filter_map]; rfl
    have hm : (B'.map σ).filter (fun u => (K (σ x) u).val == 2) =
        (B'.filter (fun u => (K (σ x) (σ u)).val == 2)).map σ := by
      rw [List.filter_map]; rfl
    rw [ht, hm, List.length_map]
    split
    · rfl
    · cases htf : B'.filter (fun u => (K (σ x) (σ u)).val == 1) with
      | nil =>
        simp only [List.map_nil, List.length_map, List.any_map]
        rfl
      | cons y ys =>
        simp only [List.map_cons]
        have hrel : ((B'.filter (fun u => (K (σ x) (σ u)).val == 2)).map σ).filter
            (fun u => decide (2 ≤ (K (σ y) u).val)) =
            ((B'.filter (fun u => (K (σ x) (σ u)).val == 2)).filter
              (fun u => decide (2 ≤ (K (σ y) (σ u)).val))).map σ := by
          rw [List.filter_map]; rfl
        rw [hrel, List.isEmpty_map]
        set rel := (B'.filter (fun u => (K (σ x) (σ u)).val == 2)).filter
          (fun u => decide (2 ≤ (K (σ y) (σ u)).val))
        have hany : (rel.map σ).any (fun u => (rel.map σ).any (fun v =>
              u != v && ((K (σ y) u).val == 3 || (K (σ y) v).val == 3 || (K u v).val == 3))) =
            rel.any (fun u => rel.any (fun v =>
              u != v && ((K (σ y) (σ u)).val == 3 || (K (σ y) (σ v)).val == 3 ||
                (K (σ u) (σ v)).val == 3))) := by
          simp only [List.any_map, Function.comp_def]
          congr 1; funext u; congr 1; funext v
          have hne : (σ u != σ v) = (u != v) := by
            apply Bool.eq_iff_iff.mpr
            rw [bne_iff_ne, bne_iff_ne]
            exact not_congr σ.injective.eq_iff
          rw [hne]
        rw [hany]

theorem orderCost_comp_perm {n : Nat} (K : Fin n → Fin n → Fin 4)
    (σ π : Equiv.Perm (Fin n)) :
    orderCost (fun i j => K (σ i) (σ j)) π = orderCost K (π.trans σ) := by
  unfold orderCost
  apply Finset.sum_congr rfl
  intro t _
  split
  · rfl
  · rw [stepCost_comp_perm K σ (π t), List.map_map]
    rfl

theorem isPrincipal_comp_perm {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    (K : Fin n → Fin n → Fin 4) (σ : Equiv.Perm (Fin n)) :
    IsPrincipal (fun u => σ.symm (φ u)) (fun i => b (σ i)) (fun i j => K (σ i) (σ j)) ↔
      IsPrincipal φ b K := by
  unfold IsPrincipal
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
    · have h := h1 (σ.symm i) (by simpa using hi)
      rwa [fiber_comp_perm, σ.apply_symm_apply] at h
    · have h := h2 (σ.symm i) (σ.symm j) (fun heq => hij (σ.symm.injective heq))
      simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
    · rw [fiber_comp_perm]; exact h1 (σ i) hi
    · exact h2 (σ i) (σ j) (fun heq => hij (σ.injective heq))

theorem isExceptionalOctahedron_comp_perm {n : Nat} (φ : Fin 7 → Fin n) (b : Fin n → Bool)
    {K : Fin n → Fin n → Fin 4} (hsym : ∀ i j, K i j = K j i) (σ : Equiv.Perm (Fin n)) :
    IsExceptionalOctahedron (fun u => σ.symm (φ u)) (fun i => b (σ i))
        (fun i j => K (σ i) (σ j)) ↔
      IsExceptionalOctahedron φ b K := by
  unfold IsExceptionalOctahedron
  rw [interpartWeight_comp_perm φ hsym σ]
  have hcard_eq : ∀ (i : Fin n) (r : Nat),
      (Finset.univ.filter (fun j : Fin n => (K (σ i) (σ j)).val = r)).card =
      (Finset.univ.filter (fun j : Fin n => (K (σ i) j).val = r)).card := by
    intro i r
    apply Finset.card_bij (fun j _ => σ j)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ h; exact σ.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨σ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
        σ.apply_symm_apply y⟩
  constructor
  · rintro ⟨hn, hb, ⟨a, ha, hrest⟩, hw, hpos, hdeg⟩
    refine ⟨hn, fun i => by simpa using hb (σ.symm i),
      ⟨σ a, by rwa [← fiber_comp_perm φ σ a], fun j hj => ?_⟩, hw, ?_, ?_⟩
    · have h := hrest (σ.symm j) (fun heq => hj (by rw [← heq, σ.apply_symm_apply]))
      rwa [fiber_comp_perm, σ.apply_symm_apply] at h
    · intro i j hij
      have h := hpos (σ.symm i) (σ.symm j) (fun heq => hij (σ.symm.injective heq))
      rw [blockWeight_comp_perm, σ.apply_symm_apply, σ.apply_symm_apply] at h
      simpa using h
    · intro i
      have ⟨h2, h3⟩ := hdeg (σ.symm i)
      rw [hcard_eq (σ.symm i) 2, σ.apply_symm_apply] at h2
      rw [hcard_eq (σ.symm i) 3, σ.apply_symm_apply] at h3
      exact ⟨h2, h3⟩
  · rintro ⟨hn, hb, ⟨a, ha, hrest⟩, hw, hpos, hdeg⟩
    refine ⟨hn, fun i => hb (σ i),
      ⟨σ.symm a, by rw [fiber_comp_perm, σ.apply_symm_apply]; exact ha, fun j hj => ?_⟩, hw, ?_, ?_⟩
    · rw [fiber_comp_perm]
      exact hrest (σ j) (fun heq => hj (by rw [← heq, σ.symm_apply_apply]))
    · intro i j hij
      rw [blockWeight_comp_perm]
      exact hpos (σ i) (σ j) (fun heq => hij (σ.injective heq))
    · intro i
      rw [hcard_eq i 2, hcard_eq i 3]
      exact hdeg (σ i)

/-! ### Proof of Challenge 2 (`CubicCensusBound`) -/

/-- Proof of Challenge 2 (`CubicCensusBound`): every valid §3 rank profile on
`2 ≤ n ≤ 6` connected blocks is principal, beats `w / 2` along an insertion ordering,
or is an exceptional octahedral profile. -/
theorem cubic_census_bound : CubicCensusBound := by
  intro n φ b K hV
  rcases hV with ⟨hn2, hn6, ⟨hsurj, hconn⟩, hnsmall, ⟨a0, ha0_card, ha0_b⟩,
    hdiag, hsym, hpar, htri⟩
  -- Step 1: Normalize partition `φ` to its canonical RGS `r ∈ connRGS` via permutation `σ`.
  let r := rgsOfFun φ
  have hr_all : r ∈ allRGS7 := rgsOfFun_mem_allRGS7 φ
  rcases rgsOfFun_perm φ hsurj with ⟨hr_num, σ, hσ⟩
  change rgsNumBlocks r = n at hr_num
  let φr : Fin 7 → Fin n := fun u => σ.symm (φ u)
  let br : Fin n → Bool := fun i => b (σ i)
  let Kr : Fin n → Fin n → Fin 4 := fun i j => K (σ i) (σ j)
  have hφr_val : ∀ u : Fin 7, (φr u).val = r.getD u.val 7 := by
    intro u
    rcases hσ u with ⟨hlt, hu⟩
    have : φr u = ⟨r.getD u.val 7, hlt⟩ := by
      dsimp only [φr]; rw [hu, σ.symm_apply_apply]
    exact congrArg Fin.val this
  have hsurj_r : Function.Surjective φr := σ.symm.surjective.comp hsurj
  have hconn_r : ∀ i : Fin n, ConnectedInT (fiber φr i) := fun i => by
    rw [fiber_comp_perm]; exact hconn (σ i)
  have hr_conn : r ∈ connRGS := by
    rw [mem_connRGS_iff]
    refine ⟨hr_all, ?_⟩
    unfold isConn26
    rw [hr_num, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      rgsAllConn_iff hr_num hφr_val]
    exact ⟨⟨hn2, hn6⟩, hconn_r⟩
  -- Step 2: Normalize anchor bit (`b_use anc = false`) by optional global bit-flip.
  have hanc_lt : rgsAnchorIdx r < n := by
    rw [← hr_num]; exact rgsAnchorIdx_lt r (by omega)
  let anc : Fin n := ⟨rgsAnchorIdx r, hanc_lt⟩
  let flipped : Bool := br anc
  let bUse : Fin n → Bool := fun i => if flipped then !(br i) else br i
  have hbUse_anc : bUse anc = false := by
    dsimp only [bUse, flipped]
    exact (by decide : ∀ x : Bool, (if x then !x else x) = false) (br anc)
  have hcUse_mem : packCut bUse ∈ rgsCuts r := by
    unfold rgsCuts
    by_cases hsm : rgsIsSmall r = true
    · simp only [hsm, ↓reduceIte, hr_num, List.mem_filter, List.mem_range, Bool.not_eq_true']
      refine ⟨packCut_lt bUse, ?_⟩
      have := testBit_packCut bUse anc
      rw [hbUse_anc] at this
      exact this
    · have hsmf : rgsIsSmall r = false := Bool.eq_false_iff.mpr hsm
      simp only [hsmf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
      have hnot_sm : ¬ IsSmall φ := by
        intro h
        apply hsm
        rw [rgsIsSmall_iff hr_num hφr_val]
        rcases h with h4 | ⟨h5, hall⟩
        · exact Or.inl h4
        · exact Or.inr ⟨h5, fun i => by rw [fiber_comp_perm]; exact hall (σ i)⟩
      have hb0 : ∀ i : Fin n, br i = false := fun i => hnsmall hnot_sm (σ i)
      have hbUse0 : ∀ i : Fin n, bUse i = false := fun i => by
        simp [bUse, flipped, hb0]
      exact packCut_eq_zero_of_false hbUse0
  have hflip_props : flipped = true →
      n ≤ 5 ∧ rgsCanPrinc r (packCut bUse) = false := by
    intro hfl
    have hsm_φ : IsSmall φ := by
      by_contra hns
      have := hnsmall hns (σ anc)
      dsimp only [flipped, br] at hfl
      rw [this] at hfl
      exact Bool.false_ne_true hfl
    have hn5 : n ≤ 5 := by rcases hsm_φ with h4 | ⟨h5, _⟩ <;> omega
    refine ⟨hn5, ?_⟩
    cases hcp : rgsCanPrinc r (packCut bUse)
    · rfl
    · exfalso
      have hall := (rgsCanPrinc_iff hr_num hsurj_r hφr_val
          (fun i => (testBit_packCut bUse i).symm)).mp hcp
      have h1 := hall (σ.symm a0) (by
        simp [bUse, br, hfl, ha0_b])
      rw [fiber_comp_perm, σ.apply_symm_apply] at h1
      omega
  -- Step 3: Look up the kernel-verified canonical problem & certificate for `(r, packCut bUse)`.
  rcases connRGS_cut_mapped r hr_conn (packCut bUse) hcUse_mem with ⟨wit, hwit⟩
  unfold checkMapEntry checkMapEntryPre at hwit
  dsimp only at hwit
  rw [Bool.and_eq_true] at hwit
  have hprobOk := hwit.1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hprobOk
  rcases hprobOk with ⟨⟨hpermOrd, hflipGuard⟩, hmatchProb⟩
  rw [hr_num] at hpermOrd
  cases hgetp : probTriesGet mkProbTries (wit &&& 1023) with
  | none => rw [hgetp] at hmatchProb; simp at hmatchProb
  | some p =>
    rw [hgetp] at hmatchProb
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatchProb
    rcases hmatchProb with ⟨⟨⟨⟨hpn, hpw⟩, hpc⟩, hpcp⟩, hpex⟩
    rw [hr_num] at hpn hpw hpc
    rcases probTriesGet_ok hgetp with ⟨cert, hcert⟩
    rcases permOfOrd hpermOrd with ⟨τ, hτ⟩
    -- Step 4: Transport `(φr, bUse, Kr)` by `τ` (and `flipBit`) to match canonical problem `p`.
    let flipBit : Bool := (((wit >>> 28) &&& 1) == 1)
    let φp : Fin 7 → Fin n := fun u => τ.symm (φr u)
    let bp : Fin n → Bool := fun i => if flipBit then !(bUse (τ i)) else bUse (τ i)
    let Kp : Fin n → Fin n → Fin 4 := fun i j => Kr (τ i) (τ j)
    have hKp_met : IsMetric Kp :=
      ⟨fun i => hdiag (σ (τ i)), fun i j => hsym (σ (τ i)) (σ (τ j)),
       fun i j k => htri (σ (τ i)) (σ (τ j)) (σ (τ k))⟩
    have hWp : ∀ i j : Fin n, i.val < j.val →
        blockWeight φp i j = getW p.wPack i.val j.val := by
      intro i j hij
      rw [blockWeight_comp_perm, hpw, getW_permWPack n (rgsWPack r) _ i.val j.val hij j.isLt,
        ← hτ i, ← hτ j]
      have hne : τ i ≠ τ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val (τ.injective h))
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact getW_rgsWPack_eq_blockWeight hn6 hφr_val hlt
      · rw [blockWeight_symm φr (τ i) (τ j), getW, pairIdx_symm']
        exact getW_rgsWPack_eq_blockWeight hn6 hφr_val hgt
    have hbp : ∀ i : Fin n, bp i = p.cPack.testBit i.val := by
      intro i
      rw [hpc, testBit_permCPack i, ← hτ i, testBit_packCut bUse (τ i)]
    have hpar_p : ∀ i j : Fin n, 0 < blockWeight φp i j →
        if bp i = bp j then (Kp i j).val = 2 else (Kp i j).val = 1 ∨ (Kp i j).val = 3 := by
      intro i j hpos
      rw [blockWeight_comp_perm, blockWeight_comp_perm] at hpos
      have hp0 := hpar (σ (τ i)) (σ (τ j)) hpos
      have hbe : (bp i = bp j) ↔ (b (σ (τ i)) = b (σ (τ j))) := by
        dsimp only [bp, bUse, br]
        cases flipBit <;> cases flipped <;> cases b (σ (τ i)) <;> cases b (σ (τ j)) <;> decide
      simpa only [hbe] using hp0
    have hmatch : MasksMatch (initMasksOf n p.wPack p.cPack) Kp :=
      masksMatch_initMasksOf hWp hbp hpar_p
    have hcert' : checkCert n p.wPack p.cPack p.canPrinc p.isExcepPair
        (initMasksOf n p.wPack p.cPack) cert = true := by
      unfold checkCanonProb at hcert
      rwa [hpn] at hcert
    -- Step 5: Apply kernel soundness and transport the resulting case back to `(φ, b, K)`.
    rcases checkCert_sound hKp_met hWp (blockWeight_symm φp) hbp cert
        (initMasksOf n p.wPack p.cPack) hmatch hcert' with
      ⟨hcp_true, hK_princ⟩ | ⟨πp, hπp⟩ | ⟨hex_true, hn6_eq, hbp0, hw38, hpos_iff, hdeg⟩
    · -- Case 1: Principal
      have hcp_r : rgsCanPrinc r (packCut bUse) = true := by
        unfold rgsCanPrinc; rw [← hpcp]; exact hcp_true
      have hflipBit_f : flipBit = false := by
        rcases hflipGuard with hf | hcpf
        · exact hf
        · rw [hcpf] at hpcp; rw [hcp_true] at hpcp; exact absurd hpcp.symm (by decide)
      have hflipped_f : flipped = false := by
        cases hf : flipped
        · rfl
        · have ⟨_, hcpf⟩ := hflip_props hf
          rw [hcpf] at hcp_r; exact absurd hcp_r (by decide)
      have hbUse_eq : bUse = br := by funext i; dsimp only [bUse]; rw [hflipped_f]; rfl
      have hbp_eq : bp = fun i => br (τ i) := by
        funext i; dsimp only [bp]; rw [hflipBit_f, hbUse_eq]; rfl
      have hprinc_p : IsPrincipal φp bp Kp := by
        refine ⟨fun i hbi => ?_, hK_princ⟩
        rw [fiber_comp_perm]
        have hall := (rgsCanPrinc_iff hr_num hsurj_r hφr_val
            (fun i => (testBit_packCut bUse i).symm)).mp hcp_r
        rw [hbp_eq] at hbi
        exact hall (τ i) (by rw [hbUse_eq]; exact hbi)
      rw [hbp_eq] at hprinc_p
      have hprinc_r := (isPrincipal_comp_perm φr br Kr τ).mp hprinc_p
      exact Or.inl ((isPrincipal_comp_perm φ b K σ).mp hprinc_r)
    · -- Case 2: Strict ordering bound
      have hπr : 2 * orderCost Kr (πp.trans τ) < interpartWeight φr Kr := by
        rw [← orderCost_comp_perm Kr τ πp,
          ← interpartWeight_comp_perm φr (fun i j => hsym (σ i) (σ j)) τ]
        exact hπp
      have hπ : 2 * orderCost K ((πp.trans τ).trans σ) < interpartWeight φ K := by
        rw [← orderCost_comp_perm K σ (πp.trans τ), ← interpartWeight_comp_perm φ hsym σ]
        exact hπr
      exact Or.inr (Or.inl ⟨(πp.trans τ).trans σ, hπ⟩)
    · -- Case 3: Exceptional octahedron
      have hflipped_f : flipped = false := by
        cases hf : flipped
        · rfl
        · have ⟨hn5, _⟩ := hflip_props hf; omega
      have hflipBit_f : flipBit = false := by
        cases hf : flipBit
        · rfl
        · exfalso
          have h0 := hbp0 (τ.symm anc)
          dsimp only [bp] at h0
          rw [hf, τ.apply_symm_apply, hbUse_anc] at h0
          exact Bool.false_ne_true h0.symm
      have hbUse_eq : bUse = br := by funext i; dsimp only [bUse]; rw [hflipped_f]; rfl
      have hbp_eq : bp = fun i => br (τ i) := by
        funext i; dsimp only [bp]; rw [hflipBit_f, hbUse_eq]; rfl
      have hex_r : rgsIsExcepPair r = true := by rw [← hpex]; exact hex_true
      rcases rgsIsExcepPair_imp hr_num hsurj_r hφr_val hex_r with ⟨_, a, ha_mem, ha_rest⟩
      have hex_p : IsExceptionalOctahedron φp bp Kp := by
        refine ⟨hn6_eq, hbp0, ⟨τ.symm a, ?_, ?_⟩, hw38, hpos_iff, hdeg⟩
        · rw [fiber_comp_perm, τ.apply_symm_apply]; exact ha_mem
        · intro j hj
          rw [fiber_comp_perm]
          exact ha_rest (τ j) (fun heq => hj (by rw [← heq, τ.symm_apply_apply]))
      rw [hbp_eq] at hex_p
      have hex_r_obj :=
        (isExceptionalOctahedron_comp_perm φr br (fun i j => hsym (σ i) (σ j)) τ).mp hex_p
      exact Or.inr (Or.inr ((isExceptionalOctahedron_comp_perm φ b hsym σ).mp hex_r_obj))

end CubicCensus
