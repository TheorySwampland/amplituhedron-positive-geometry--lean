import Boundary.CauchyBinet
import Boundary.Shuffle

/-! # The physical halfspaces of the tree amplituhedron

We expand the determinant of the stacked frame via Cauchy–Binet. Indexing
by eight-sets allows each principal minor to be evaluated in its own order.
Those omitting an external label vanish. For all others, the order with
the four external labels last reduces the source factor to a block upper
triangular determinant, and `det_joinRows_pos` gives the target sign.
-/

noncomputable section

namespace Boundary


open Finset Matrix
open OAI.Problem336.CauchyBinet

-- Keep the elaborator away from the permutation expansion at size eight.
attribute [local irreducible] Matrix.det Positive

/-- The four coordinate rows selected by `I`. -/
def selector (I : Fin 4 → Fin 10) : Source :=
  (1 : Mat 10 10 ℝ).submatrix I id

lemma selector_mul (I : Fin 4 → Fin 10) (Z : Data) :
    selector I * Z = Z.submatrix I id :=
  Matrix.one_submatrix_mul I (Equiv.refl _) Z

/-- Principal minor of the reversed product in the Cauchy–Binet expansion. -/
def wallTerm (C : Source) (Z : Data) (I : Fin 4 → Fin 10) (s : Finset (Fin 10)) : ℝ :=
  ((Z * stack C (selector I)).submatrix (Subtype.val : s → Fin 10) Subtype.val).det

lemma bracket_expansion (C : Source) (Z : Data) (I : Fin 4 → Fin 10) :
    bracket (C * Z) Z I =
      ∑ s ∈ (univ : Finset (Fin 10)).powersetCard 8, wallTerm C Z I s := by
  unfold bracket
  rw [← selector_mul, ← stack_mul, det_mul_eq_sum_principal_minors, Fintype.card_fin]
  rfl

lemma wallTerm_reindex (C : Source) (Z : Data) (I : Fin 4 → Fin 10)
    (s : Finset (Fin 10)) (e : Fin 8 ≃ ↥s) :
    wallTerm C Z I s =
      (Z.submatrix (fun i => (e i).val) id).det *
      ((stack C (selector I)).submatrix id (fun i => (e i).val)).det := by
  unfold wallTerm
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.det_mul]
  exact congrArg Matrix.det (Matrix.submatrix_mul Z (stack C (selector I))
    (fun i => (e i).val) id (fun i => (e i).val) Function.bijective_id)

lemma wallTerm_omit (C : Source) (Z : Data) (I : Fin 4 → Fin 10)
    {s : Finset (Fin 10)} (hs : s.card = 8) (j : Fin 4) (hj : I j ∉ s) :
    wallTerm C Z I s = 0 := by
  let e := (s.orderIsoOfFin hs).toEquiv
  rw [wallTerm_reindex C Z I s e]
  apply mul_eq_zero_of_right
  apply Matrix.det_eq_zero_of_row_eq_zero (Fin.natAdd 4 j)
  intro k
  have hm : I j ≠ (e k).val := by
    intro h
    apply hj
    rw [h]
    exact (e k).property
  simp only [Matrix.submatrix_apply, id_eq, stack_natAdd, selector, Matrix.one_apply, ite_eq_right hm]

lemma det_selector_minor (C : Source) {T I : Fin 4 → Fin 10}
    (hi : StrictMono I) (hd : ∀ i j, T i ≠ I j) :
    ((stack C (selector I)).submatrix id (joinRows T I)).det = (C.submatrix id T).det := by
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv (m := 4) (n := 4)
  have el (i : Fin 4) : e (Sum.inl i) = Fin.castAdd 4 i := rfl
  have er (i : Fin 4) : e (Sum.inr i) = Fin.natAdd 4 i := rfl
  have h :
      ((stack C (selector I)).submatrix id (joinRows T I)).submatrix e e =
      Matrix.fromBlocks (C.submatrix id T) (C.submatrix id I) (0 : Chart) (1 : Chart) := by
    ext (i | i) (j | j) <;>
      simp only [Matrix.submatrix_apply, id_eq, el, er, joinRows_left, joinRows_right, stack_castAdd, stack_natAdd,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, selector, Matrix.zero_apply, Matrix.one_apply, hi.injective.eq_iff]
    exact ite_eq_right (hd j i).symm
  rw [← Matrix.det_submatrix_equiv_self e, h, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- The term supporting an ordered source minor. The first determinant is taken in
the order `T ++ I`, so the parity lemma is needed even though `T` and `I` are sorted. -/
lemma wallTerm_join (C : Source) (Z : Data) {T I : Fin 4 → Fin 10}
    (ht : StrictMono T) (hi : StrictMono I) (hd : ∀ i j, T i ≠ I j)
    {s : Finset (Fin 10)} (hs : s.card = 8) (hm : ∀ i, joinRows T I i ∈ s) :
    wallTerm C Z I s = (Z.submatrix (joinRows T I) id).det * (C.submatrix id T).det := by
  let e := indexEquiv s hs (joinRows T I) (joinRows_injective ht hi hd) hm
  rw [wallTerm_reindex C Z I s e]
  exact congrArg (fun x => (Z.submatrix (joinRows T I) id).det * x)
    (det_selector_minor C hi hd)

/-- Every nonzero term comes from a four-set disjoint from both pairs. -/
lemma wallTerm_cases (Z : Data) {I : Fin 4 → Fin 10}
    (hI : TwoPairs I) (s : Finset (Fin 10))
    (hs : s ∈ (univ : Finset (Fin 10)).powersetCard 8) :
    (∀ C, wallTerm C Z I s = 0) ∨ ∃ T : Fin 4 → Fin 10, StrictMono T ∧ (∀ i j, T i ≠ I j) ∧
      ∀ C, wallTerm C Z I s = (Z.submatrix (joinRows T I) id).det * (C.submatrix id T).det := by
  have hs8 := (mem_powersetCard.mp hs).2
  by_cases h : ∀ j, I j ∈ s
  · let r := univ.image I
    have hrs : r ⊆ s := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact h j
    have hr4 : r.card = 4 := by simp [r, card_image_of_injective _ hI.1.injective]
    have hc : (s \ r).card = 4 := by rw [card_sdiff_of_subset hrs, hs8, hr4]
    let T := (s \ r).orderEmbOfFin hc
    have hm (i : Fin 4) := mem_sdiff.mp ((s \ r).orderEmbOfFin_mem hc i)
    have hd : ∀ i j, T i ≠ I j := by
      intro i j he
      apply (hm i).2
      exact mem_image.mpr ⟨j, mem_univ j, he.symm⟩
    have hj : ∀ i, joinRows T I i ∈ s := by
      intro i
      refine Fin.addCases (m := 4) (n := 4) (fun u => ?_) (fun u => ?_) i
      · rw [joinRows_left]
        exact (hm u).1
      · rw [joinRows_right]
        exact h u
    exact Or.inr ⟨T, T.strictMono, hd, fun C => wallTerm_join C Z T.strictMono hI.1 hd hs8 hj⟩
  · obtain ⟨j, hj⟩ := not_forall.mp h
    exact Or.inl (fun C => wallTerm_omit C Z I hs8 j hj)

/-- Scaling one source row away from the four fixed external labels scales the
bracket. The entries on the external labels may change arbitrarily. -/
theorem bracket_smul_of_row (Z : Data) (C D : Source) {I : Fin 4 → Fin 10}
    (hI : TwoPairs I) (k : Fin 4) (r : ℝ) (hother : ∀ i, i ≠ k → C i = D i)
    (h : ∀ j, (∀ i, j ≠ I i) → C k j = r * D k j) :
    bracket (C * Z) Z I = r * bracket (D * Z) Z I := by
  rw [bracket_expansion, bracket_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rcases wallTerm_cases Z hI s hs with hz | ⟨T, _, hd, he⟩
  · rw [hz C, hz D, mul_zero]
  have heq : C.submatrix id T =
      (D.submatrix id T).updateRow k (r • (D.submatrix id T) k) := by
    ext i j
    by_cases hi : i = k
    · subst i
      rw [Matrix.updateRow_self]
      exact h (T j) (hd j)
    · rw [Matrix.updateRow_ne hi]
      exact congrFun (hother i hi) (T j)
  rw [he C, he D, heq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    mul_left_comm]

/-- A row supported on the four external labels kills the bracket, without
sign restrictions on the source or data. -/
theorem bracket_eq_zero_of_support (Z : Data) (C : Source) {I : Fin 4 → Fin 10}
    (hI : TwoPairs I) (k : Fin 4) (h : ∀ j, (∀ i, j ≠ I i) → C k j = 0) :
    bracket (C * Z) Z I = 0 := by
  have h₀ := bracket_smul_of_row Z C C hI k 0 (fun _ _ => rfl)
    (fun j hj => (h j hj).trans (zero_mul _).symm)
  exact h₀.trans (zero_mul _)

lemma wallTerm_nonneg {Z : Data} {C : Source} {I : Fin 4 → Fin 10}
    (hZ : Positive Z) (hC : Nonnegative C) (hI : TwoPairs I)
    (s : Finset (Fin 10)) (hs : s ∈ (univ : Finset (Fin 10)).powersetCard 8) :
    0 ≤ wallTerm C Z I s := by
  rcases wallTerm_cases Z hI s hs with hz | ⟨T, ht, hd, he⟩
  · exact le_of_eq (hz C).symm
  rw [he C]
  exact mul_nonneg (det_joinRows_pos hZ ht hI hd).le (hC T ht)

/-- Each physical bracket is nonnegative in any nonnegative source frame. -/
theorem bracket_nonneg {Z : Data} {C : Source} {I : Fin 4 → Fin 10}
    (hZ : Positive Z) (hC : Nonnegative C) (hI : TwoPairs I) :
    0 ≤ bracket (C * Z) Z I := by
  rw [bracket_expansion]
  exact sum_nonneg (wallTerm_nonneg hZ hC hI)

/-- A single term bounds the whole bracket from below. -/
theorem bracket_lower_bound {Z : Data} {C : Source} {I : Fin 4 → Fin 10}
    (hZ : Positive Z) (hC : Nonnegative C) (hI : TwoPairs I)
    {T : Fin 4 → Fin 10} (hT : StrictMono T) (hd : ∀ i j, T i ≠ I j) :
    (Z.submatrix (joinRows T I) id).det * (C.submatrix id T).det ≤ bracket (C * Z) Z I := by
  rw [bracket_expansion]
  let s := univ.image (joinRows T I)
  have hs : s.card = 8 := by simp [s, card_image_of_injective _ (joinRows_injective hT hI.1 hd)]
  have hm (i : Fin 8) : joinRows T I i ∈ s := mem_image_of_mem _ (mem_univ i)
  rw [← wallTerm_join C Z hT hI.1 hd hs hm]
  exact single_le_sum (wallTerm_nonneg hZ hC hI) (mem_powersetCard.mpr ⟨subset_univ _, hs⟩)

/-- One strictly positive disjoint minor suffices for strict positivity. -/
theorem bracket_pos {Z : Data} {C : Source} {I : Fin 4 → Fin 10}
    (hZ : Positive Z) (hC : Nonnegative C) (hI : TwoPairs I)
    {T : Fin 4 → Fin 10} (hT : StrictMono T) (hd : ∀ i j, T i ≠ I j)
    (hpos : 0 < (C.submatrix id T).det) :
    0 < bracket (C * Z) Z I := by
  exact lt_of_lt_of_le (mul_pos (det_joinRows_pos hZ hT hI hd) hpos)
    (bracket_lower_bound hZ hC hI hT hd)

/-- Vanishing is a source support condition independent of the positive data. -/
theorem bracket_eq_zero_iff {Z : Data} {C : Source} {I : Fin 4 → Fin 10}
    (hZ : Positive Z) (hC : Nonnegative C) (hI : TwoPairs I) :
    bracket (C * Z) Z I = 0 ↔
      ∀ T : Fin 4 → Fin 10, StrictMono T → (∀ i j, T i ≠ I j) → (C.submatrix id T).det = 0 := by
  constructor
  · intro he T ht hd
    by_contra hn
    exact (bracket_pos hZ hC hI ht hd (lt_of_le_of_ne (hC T ht) (Ne.symm hn))).ne' he
  · intro h
    rw [bracket_expansion]
    apply sum_eq_zero
    intro s hs
    rcases wallTerm_cases Z hI s hs with hz | ⟨T, ht, hd, he⟩
    · exact hz C
    rw [he C, h T ht hd, mul_zero]

/-- A change of frame can reverse both signs, but cannot reverse only one. -/
theorem bracket_mul_nonneg {Z : Data} {C : Source} {I J : Fin 4 → Fin 10}
    (hZ : Positive Z) (hC : Nonnegative C) (hI : TwoPairs I) (hJ : TwoPairs J)
    (U : Chart) : 0 ≤ bracket (U * (C * Z)) Z I * bracket (U * (C * Z)) Z J := by
  rw [bracket_mul_left, bracket_mul_left, mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (bracket_nonneg hZ hC hI)
    (bracket_nonneg hZ hC hJ))

/-- This sign constraint holds in any frame on the chart of the denominator. -/
theorem bracket_div_nonneg {Z : Data} {C : Source} {I J : Fin 4 → Fin 10}
    (hZ : Positive Z) (hC : Nonnegative C) (hI : TwoPairs I) (hJ : TwoPairs J)
    (U : Chart) (hchart : bracket (U * (C * Z)) Z J ≠ 0) :
    0 ≤ bracket (U * (C * Z)) Z I / bracket (U * (C * Z)) Z J := by
  have h := bracket_mul_nonneg hZ hC hI hJ U
  apply (mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero hchart)).mp
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ hchart]
  exact h

end Boundary
