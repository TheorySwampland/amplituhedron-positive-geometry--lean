/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified by Lacia for this project. Source excerpts and division into
smaller modules are recorded in ORIGIN. See ../../LICENSE.
-/
module

public import PaperLib.Analysis.ExpPolynomial.SignBound

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Exponential-kernel determinant positivity -/

section ExponentialKernel

/-- **Strict positivity of exponential-kernel determinants**: for strictly increasing real
sequences $x_0 < \dots < x_{n-1}$ and $y_0 < \dots < y_{n-1}$, the generalized Vandermonde
matrix $(\exp(x_i y_j))_{i,j}$ has strictly positive determinant. -/
theorem det_exp_mul_pos {n : ℕ} {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0 < (Matrix.of fun i j ↦ exp (x i * y j)).det := by
  induction n with
  | zero => rw [Matrix.det_isEmpty]; exact zero_lt_one
  | succ n ih =>
    classical
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ exp (x i * y j)
    let M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun t ↦
      Matrix.of fun i j ↦ exp (Function.update x (Fin.last n) t i * y j)
    let c : Fin (n + 1) → ℝ := fun j ↦
      (-1 : ℝ) ^ (n + j.val) * (A.submatrix Fin.castSucc j.succAbove).det
    have hf_eq : ∀ t : ℝ, (M t).det = expPoly c y t := fun t ↦ by
      rw [Matrix.det_succ_row (M t) (Fin.last n), expPoly_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (M t).submatrix (Fin.last n).succAbove j.succAbove =
          A.submatrix Fin.castSucc j.succAbove := by
        ext i k; simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, A, Matrix.of_apply,
          Function.update_of_ne (Fin.castSucc_lt_last i).ne]
      rw [hsub]; simp only [M, Matrix.of_apply, Function.update_self, Fin.val_last, c]; ring_nf
    have hM_last : M (x (Fin.last n)) = A := by
      ext i j; simp only [M, A, Matrix.of_apply, Function.update_eq_self]
    have hcs : StrictMono (Fin.castSucc : Fin n → Fin (n + 1)) := fun _ _ h ↦ h
    have hx_sub : StrictMono (x ∘ Fin.castSucc) := hx.comp hcs
    have hy_sub : StrictMono (y ∘ Fin.castSucc) := hy.comp hcs
    have hc_last_pos : 0 < c (Fin.last n) := by
      have hsub_eq : A.submatrix Fin.castSucc (Fin.last n).succAbove =
          Matrix.of fun i j : Fin n ↦
            exp ((x ∘ Fin.castSucc) i * (y ∘ Fin.castSucc) j) := by
        ext i j; simp [A, Fin.succAbove_last]
      have heven : (-1 : ℝ) ^ (n + (Fin.last n).val) = 1 := by
        simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [show c (Fin.last n) = (-1 : ℝ) ^ (n + (Fin.last n).val) *
          (A.submatrix Fin.castSucc (Fin.last n).succAbove).det from rfl,
        heven, one_mul, hsub_eq]
      exact ih hx_sub hy_sub
    have hzero_prev : ∀ k : Fin n, expPoly c y (x (Fin.castSucc k)) = 0 := fun k ↦ by
      rw [← hf_eq]
      exact Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last k).ne (by ext j; simp [M])
    let S₀ : Finset ℝ := Finset.univ.image (x ∘ Fin.castSucc)
    have hS₀_card : S₀.card = n := by
      rw [Finset.card_image_of_injective _ hx_sub.injective, Finset.card_fin]
    have hne_ge : ∀ t, x (Fin.last n) ≤ t → expPoly c y t ≠ 0 := by
      intro t ht hft
      have ht_not_S₀ : t ∉ S₀ := fun ht_mem ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ht_mem
        have := hx (Fin.castSucc_lt_last k); change x (Fin.castSucc k) = t at hk; linarith
      have hS_zero : ∀ z ∈ insert t S₀, expPoly c y z = 0 := fun z hz ↦
        (Finset.mem_insert.mp hz).elim (· ▸ hft) fun hz₀ ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz₀; exact hzero_prev k
      have hbound : (insert t S₀).card ≤ n := by
        simpa using sum_zeroMultiplicity_expPoly_le_card_sub_one hy ⟨Fin.last n, hc_last_pos.ne'⟩
          (S := insert t S₀) (mult := fun _ ↦ 1) fun z hz ↦
            ⟨le_rfl, (hasZeroMultiplicityAt_one_iff _ z).mpr (hS_zero z hz)⟩
      rw [Finset.card_insert_of_notMem ht_not_S₀, hS₀_card] at hbound; omega
    have hev_pos : ∀ᶠ t in Filter.atTop, 0 < expPoly c y t :=
      (expPoly_tendsto_atTop_sign hy hc_last_pos.ne'
        fun j hj ↦ (not_lt_of_ge (Fin.le_last j) hj).elim).mono fun t ht ↦
          pos_of_mul_pos_right ht hc_last_pos.le
    obtain ⟨T, hT_pos, hT_ge⟩ :=
      (hev_pos.and (Filter.eventually_ge_atTop (x (Fin.last n)))).exists
    have hval_pos : 0 < expPoly c y (x (Fin.last n)) := by
      by_contra hle
      have hlt : expPoly c y (x (Fin.last n)) < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) (hne_ge _ le_rfl)
      obtain ⟨t₀, ht₀_Icc, ht₀_zero⟩ := intermediate_value_Icc hT_ge
        (contDiff_expPoly c y).continuous.continuousOn ⟨hlt.le, hT_pos.le⟩
      exact hne_ge t₀ ht₀_Icc.1 ht₀_zero
    rwa [← hf_eq, hM_last] at hval_pos

end ExponentialKernel

end PaperLib.Real
