import Boundary.MinorCertificate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A strictly positive \(10\times 8\) external matrix

In zero-based indices, removing rows \(i<j\) gives the ordered determinant
\(j-i\). We prove this simultaneously for all row choices from two independent
linear relations, without expanding the permutations of eight elements.
-/

noncomputable section

namespace Boundary

open Matrix

private def weight (a : ℝ) (k : Fin 10) : ℝ := (-1 : ℝ) ^ k.val * (a - k.val)

/-- Varying `a` gives a pencil of relations among the ten rows. -/
private theorem sample_relation (a : ℝ) : ∑ k, weight a k • sample k = 0 := by
  funext j
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, weight, sample, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
  rw [Fintype.sum_eq_single j]
  · norm_num [j.isLt, pow_succ]
    ring
  · intro k h
    simp [k.isLt, show k.val ≠ j.val from mt Fin.ext h]

private theorem relation_omit (r : Fin 10) :
    ∑ k, (weight r.val ∘ r.succAbove) k • (sample.submatrix r.succAbove id) k = 0 := by
  have h := sample_relation r.val
  rw [Fin.sum_univ_succAbove _ r, show weight r.val r = 0 by simp [weight],
    zero_smul, zero_add] at h
  exact h

private theorem sample_first_eight :
    ((sample.submatrix (Fin.last 9).succAbove id).submatrix (Fin.last 8).succAbove id) =
      (1 : Mat 8 8 ℝ) := by
  rw [Fin.succAbove_last, Fin.succAbove_last]
  ext i j
  simp [sample, Matrix.one_apply, Fin.ext_iff, i.isLt]

private theorem sample_minor_last (i : Fin 9) :
    ((sample.submatrix (Fin.last 9).succAbove id).submatrix i.succAbove id).det =
      9 - (i.val : ℝ) := by
  have h := minor_of_row_relation _ _ (relation_omit (Fin.last 9)) i (Fin.last 8)
  rw [sample_first_eight, Matrix.det_one] at h
  have hl : (weight (Fin.last 9).val ∘ (Fin.last 9).succAbove) (Fin.last 8) = 1 := by
    rw [Fin.succAbove_last]
    norm_num [weight]
  have hi : (weight (Fin.last 9).val ∘ (Fin.last 9).succAbove) i =
      (-1 : ℝ) ^ i.val * (9 - (i.val : ℝ)) := by
    rw [Fin.succAbove_last]
    norm_num [weight]
  rw [hl, hi, Fin.val_last, show (-1 : ℝ) ^ 8 = 1 by norm_num, one_mul, one_mul, mul_one] at h
  exact mul_left_cancel₀ (pow_ne_zero i.val (neg_ne_zero.mpr one_ne_zero : (-1 : ℝ) ≠ 0)) h

/-- Delete the lower index before the higher one. After the first deletion
the index of the second missing row drops by one. -/
theorem sample_minor (i j : Fin 9) (hij : i ≤ j) :
    (sample.submatrix (i.castSucc.succAbove ∘ j.succAbove) id).det =
      (j.succ.val : ℝ) - (i.val : ℝ) := by
  have hlast :
      ((sample.submatrix i.castSucc.succAbove id).submatrix (Fin.last 8).succAbove id).det =
        9 - (i.val : ℝ) := by
    rw [← sample_minor_last i]
    congr 1
    ext k l
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.castSucc_succAbove_castSucc]
  have h := minor_of_row_relation _ _ (relation_omit i.castSucc) j (Fin.last 8)
  rw [hlast] at h
  have hcoeff : (weight i.castSucc.val ∘ i.castSucc.succAbove) (Fin.last 8) =
      9 - (i.val : ℝ) := by
    rw [Function.comp_apply, Fin.succAbove_castSucc_of_le _ _ i.le_last]
    norm_num [weight]
  have hj : (weight i.castSucc.val ∘ i.castSucc.succAbove) j =
      (-1 : ℝ) ^ j.val * ((j.succ.val : ℝ) - (i.val : ℝ)) := by
    rw [Function.comp_apply, Fin.succAbove_castSucc_of_le _ _ hij]
    simp only [weight, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  rw [hcoeff, hj, Fin.val_last, show (-1 : ℝ) ^ 8 = 1 by norm_num, one_mul, mul_comm _ (9 - _)] at h
  have hi : (i.val : ℝ) < 9 := by exact_mod_cast i.isLt
  have h' := mul_left_cancel₀ (sub_ne_zero.mpr hi.ne') h
  exact mul_left_cancel₀ (pow_ne_zero j.val (neg_ne_zero.mpr one_ne_zero : (-1 : ℝ) ≠ 0)) h'

private theorem positive_by_omission {n : ℕ} (Z : Mat (n+2) n ℝ)
    (h : ∀ i j : Fin (n+1), i ≤ j →
      0 < (Z.submatrix (i.castSucc.succAbove ∘ j.succAbove) id).det) :
    Positive Z := by
  intro s hs
  obtain ⟨i, j, hij, heq⟩ := exists_omit_pair (n := n) (s := s) hs
  rw [heq]
  exact h i j hij

attribute [local irreducible] Positive Matrix.det

/-- Every ordered maximal minor of the external matrix in the review is positive. -/
theorem sample_positive : Positive sample := by
  refine positive_by_omission (n := 8) sample ?_
  intro i j hij
  rw [sample_minor i j hij]
  exact sub_pos.mpr (Nat.cast_lt.mpr (show i.val < j.succ.val from Nat.lt_succ_of_le hij))

end Boundary
