import Boundary.Discriminant
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Cubic rank equations for four projected planes

For a vector `x` in a four-dimensional quotient, the four incidence equations
are linear in a second vector. The two coordinate planes give the first two
rows in reversed order. The other rows come from the graphs. The rank test
remains polynomial when the projected span drops from two dimensions to one.
-/

noncomputable section

namespace Boundary.Transversal

open Matrix

abbrev V := Fin 4 → ℝ

/-- The two coordinates of the projection parallel to the graph of `A`. -/
def residual (A : Block) (x : V) : Fin 2 → ℝ :=
  ![x 2 - fstImage A (x 0) (x 1), x 3 - sndImage A (x 0) (x 1)]

/-- Coefficients of the form `w ↦ det(residual A x, residual A w)`. -/
def graphRow (A : Block) (x : V) : V :=
  let u := residual A x 0
  let v := residual A x 1
  ![v * A 0 0 - u * A 1 0, v * A 0 1 - u * A 1 1, -v, u]

/-- The four linear equations for a common transversal through `x`. -/
def system (A B : Block) (x : V) : Mat 4 4 ℝ :=
  Matrix.of ![![-x 1, x 0, 0, 0], ![0, 0, -x 3, x 2], graphRow A x, graphRow B x]

/-- This is a system of polynomial equations, with no rank lower bound. -/
def MinorsVanish {K : Type} [CommRing K] (M : Mat 4 4 K) : Prop :=
  ∀ i j : Fin 3 → Fin 4, (M.submatrix i j).det = 0

theorem minors_of_rank {K : Type} [Field K] {M : Mat 4 4 K}
    (h : M.rank ≤ 2) : MinorsVanish M := by
  intro i j
  by_contra hn
  have hm := (M.rank_submatrix_le i j).trans h
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hm
  exact (by decide : ¬ 3 ≤ 2) hm

/-- A two-plane in the kernel forces the cubic equations over either field. -/
theorem minors_of_kernel {K : Type} [Field K] {M : Mat 4 4 K} {P : Mat 4 2 K}
    (hP : P.rank = 2) (h : M * P = 0) : MinorsVanish M := by
  have hm := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
  rw [hP, Fintype.card_fin] at hm
  exact minors_of_rank (by omega)

/-- If the first block is nonzero then vanishing of the mixed minors forces
the second block to be parallel to the image of the first. -/
private theorem mixed {M : Mat 4 4 ℝ} {A : Block} {x : V} {k : Fin 4}
    (hM : MinorsVanish M) (h0 : M 0 = ![-x 1, x 0, 0, 0])
    (h1 : M 1 = ![0, 0, -x 3, x 2]) (hk : M k = graphRow A x)
    (hne : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    fstImage A (x 0) (x 1) * x 3 - sndImage A (x 0) (x 1) * x 2 = 0 := by
  by_contra hn
  apply hne
  constructor
  · have ht := hM ![0, 1, k] ![1, 2, 3]
    simp only [det_fin_three, Matrix.submatrix_apply, Matrix.cons_val, h0, h1, hk, graphRow, residual] at ht
    apply (mul_eq_zero.mp ?_).resolve_right hn
    linear_combination ht
  · have ht := hM ![0, 1, k] ![0, 2, 3]
    simp only [det_fin_three, Matrix.submatrix_apply, Matrix.cons_val, h0, h1, hk, graphRow, residual] at ht
    apply (mul_eq_zero.mp ?_).resolve_right hn
    linear_combination -ht

private theorem first_block_zero {A B : Block} {x : V}
    (hd : disc A B < 0) (hM : MinorsVanish (system A B x)) : x 0 = 0 ∧ x 1 = 0 := by
  by_contra hn
  have hf : pairForm A B (x 0) (x 1) ≠ 0 := fun h => hn (pairForm_zero hd h)
  obtain ⟨hr, hs⟩ := second_zero (r := x 2) (s := x 3) hf
    (mixed (k := 2) hM rfl rfl rfl hn) (mixed (k := 3) hM rfl rfl rfl hn)
  apply hn
  constructor
  · have ht := hM ![0, 2, 3] ![1, 2, 3]
    simp only [det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val, system, graphRow, residual, hr, hs] at ht
    apply (mul_eq_zero.mp ?_).resolve_right hf
    unfold pairForm
    linear_combination ht
  · have ht := hM ![0, 2, 3] ![0, 2, 3]
    simp only [det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val, system, graphRow, residual, hr, hs] at ht
    apply (mul_eq_zero.mp ?_).resolve_right hf
    unfold pairForm
    linear_combination -ht

/-- On the negative-discriminant locus the rank equations force the vector
itself to vanish, including cases where one coordinate block is zero. -/
theorem eq_zero_of_minors {A B : Block} {x : V}
    (hd : disc A B < 0) (hM : MinorsVanish (system A B x)) : x = 0 := by
  obtain ⟨hp, hq⟩ := first_block_zero hd hM
  have hdual : pairForm Aᵀ Bᵀ (x 3) (-x 2) = 0 := by
    by_contra hn
    have hr : x 2 = 0 := by
      have ht := hM ![1, 2, 3] ![0, 1, 3]
      simp only [det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val, system, graphRow, residual, hp, hq, fstImage, sndImage] at ht
      apply (mul_eq_zero.mp ?_).resolve_right hn
      simp only [pairForm, fstImage, sndImage, transpose_apply]
      linear_combination ht
    have hs : x 3 = 0 := by
      have ht := hM ![1, 2, 3] ![0, 1, 2]
      simp only [det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val, system, graphRow, residual, hp, hq, fstImage, sndImage] at ht
      apply (mul_eq_zero.mp ?_).resolve_right hn
      simp only [pairForm, fstImage, sndImage, transpose_apply]
      linear_combination -ht
    exact hn (by simp [hr, hs, pairForm, fstImage, sndImage])
  obtain ⟨hs, hr⟩ := pairForm_zero (by rwa [disc_transpose]) hdual
  have hr' := neg_eq_zero.mp hr
  funext i
  fin_cases i <;> simp [hp, hq, hr', hs]

theorem eq_zero_of_rank {A B : Block} {x : V}
    (hd : disc A B < 0) (h : (system A B x).rank ≤ 2) : x = 0 :=
  eq_zero_of_minors hd (minors_of_rank h)

end Boundary.Transversal
