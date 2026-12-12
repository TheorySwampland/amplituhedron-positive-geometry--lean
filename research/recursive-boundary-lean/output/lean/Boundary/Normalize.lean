import Boundary.Leaf
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# External basis and the quotient by the central pair

The first eight rows give an oriented basis for every positive external matrix.
Right multiplication by its inverse makes the quotient by the first two rows
the projection to the last six coordinates. The normalization is continuous in
the original eighty entries wherever the leading minor is nonzero.
-/

noncomputable section

namespace Boundary

open Matrix

section Normalization

variable {n : ℕ}

/-- Leading square block of a matrix with two extra rows, in their original order. -/
def headBlock (Z : Mat (n+2) n ℝ) : Mat n n ℝ :=
  Z.submatrix (fun i : Fin n => i.castSucc.castSucc) id

/-- Express all rows in the basis of the leading block. -/
def normalized (Z : Mat (n+2) n ℝ) : Mat (n+2) n ℝ := Z * (headBlock Z)⁻¹

theorem headBlock_pos {Z : Mat (n+2) n ℝ} (hZ : Positive Z) : 0 < (headBlock Z).det :=
  hZ (fun i : Fin n => i.castSucc.castSucc) (fun _ _ hij => hij)

theorem headBlock_normalized {Z : Mat (n+2) n ℝ} (hZ : Positive Z) : headBlock (normalized Z) = 1 := by
  change headBlock Z * (headBlock Z)⁻¹ = 1
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (headBlock_pos hZ).ne')

theorem normalized_mul_headBlock {Z : Mat (n+2) n ℝ} (hZ : Positive Z) :
    normalized Z * headBlock Z = Z :=
  Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (headBlock_pos hZ).ne')

/-- Every ordered maximal minor is scaled by the same strictly positive factor. -/
theorem normalized_minor (Z : Mat (n+2) n ℝ) (s : Fin n → Fin (n+2)) :
    ((normalized Z).submatrix s id).det =
      (Z.submatrix s id).det * (headBlock Z).det⁻¹ := by
  change (Z.submatrix s id * (headBlock Z)⁻¹).det = _
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

theorem normalized_positive {Z : Mat (n+2) n ℝ} (hZ : Positive Z) : Positive (normalized Z) := by
  intro s hs
  rw [normalized_minor]
  exact mul_pos (hZ s hs) (inv_pos.mpr (headBlock_pos hZ))

theorem continuous_headBlock : Continuous (@headBlock n) :=
  continuous_id.matrix_submatrix _ _

attribute [local irreducible] Positive Matrix.det

theorem continuousAt_normalized_of_ne {Z : Mat (n+2) n ℝ} (h : (headBlock Z).det ≠ 0) :
    ContinuousAt normalized Z := by
  have hi : ContinuousAt Inv.inv (headBlock Z) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)
  have hm : Continuous (fun p : Mat (n+2) n ℝ × Mat n n ℝ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have ht : ContinuousAt (fun W : Mat (n+2) n ℝ => (headBlock W)⁻¹) Z :=
    ContinuousAt.comp' (x := Z) (f := @headBlock n) (g := Inv.inv) hi
      (continuous_headBlock (n := n)).continuousAt
  exact ContinuousAt.comp' (x := Z)
    (f := fun W : Mat (n+2) n ℝ => (W, (headBlock W)⁻¹))
    (g := fun p : Mat (n+2) n ℝ × Mat n n ℝ => p.1 * p.2)
    hm.continuousAt (continuousAt_id.prodMk ht)

theorem continuousAt_normalized {Z : Mat (n+2) n ℝ} (hZ : Positive Z) : ContinuousAt normalized Z :=
  continuousAt_normalized_of_ne (headBlock_pos hZ).ne'

end Normalization

attribute [local irreducible] Positive Matrix.det

/-- Projection along the first two axes, in the normalized basis. -/
def quotientRow (Z : Data) (i : Fin 10) : Reach.Leaf :=
  fun j => normalized Z i j.succ.succ

def leafNine (Z : Data) : Reach.Leaf := quotientRow Z 8

def leafTen (Z : Data) : Reach.Leaf := quotientRow Z 9

/-- The fourth leaf at ratio one, before opening the fourth wall. -/
def externalLeaf (Z : Data) : Reach.Leaf := leafNine Z + leafTen Z

theorem continuousAt_quotientRow {Z : Data} (hZ : Positive Z) (i : Fin 10) :
    ContinuousAt (fun W => quotientRow W i) Z := by
  have hq : Continuous (fun W : Data => fun j : Fin 6 => W i j.succ.succ) :=
    continuous_pi fun j => continuous_id.matrix_elem i j.succ.succ
  exact ContinuousAt.comp' (x := Z) (f := @normalized 8)
    (g := fun W : Data => fun j : Fin 6 => W i j.succ.succ)
    hq.continuousAt (continuousAt_normalized (n := 8) (Z := Z) hZ)

theorem continuousAt_leafNine {Z : Data} (hZ : Positive Z) : ContinuousAt leafNine Z :=
  continuousAt_quotientRow hZ 8

theorem continuousAt_leafTen {Z : Data} (hZ : Positive Z) : ContinuousAt leafTen Z :=
  continuousAt_quotientRow hZ 9

theorem continuousAt_externalLeaf {Z : Data} (hZ : Positive Z) : ContinuousAt externalLeaf Z :=
  (continuousAt_leafNine hZ).add (continuousAt_leafTen hZ)

theorem headBlock_sample : headBlock sample = 1 := by
  ext i j
  simp [headBlock, sample, Matrix.one_apply, Fin.ext_iff, i.isLt]

theorem normalized_sample : normalized sample = sample := by
  rw [normalized, headBlock_sample, inv_one, Matrix.mul_one]

theorem leafNine_sample : leafNine sample = ![-7, 6, -5, 4, -3, 2] := by
  funext i
  unfold leafNine quotientRow
  rw [normalized_sample]
  fin_cases i <;> norm_num [sample, Matrix.cons_val, Fin.val_succ]

theorem leafTen_sample : leafTen sample = ![-6, 5, -4, 3, -2, 1] := by
  funext i
  unfold leafTen quotientRow
  rw [normalized_sample]
  fin_cases i <;> norm_num [sample, Matrix.cons_val, Fin.val_succ]

theorem externalLeaf_sample : externalLeaf sample = Reach.a₀ := by
  rw [externalLeaf, leafNine_sample, leafTen_sample]
  funext i
  fin_cases i <;> norm_num [Reach.a₀, Matrix.cons_val]

end Boundary
