import Boundary.Basis
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Coordinate tests on the physical graph chart

The graph representative has the identity on columns 1, 2, 7, 8.
The orientation factor relating it to an arbitrary frame is exactly the
physical denominator bracket when the first eight external rows are standard.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix

attribute [local irreducible] Matrix.det Matrix.inv

/-- Insert free columns in the order 3, 4, 5, 6 between the two pivot pairs. -/
def lift (y : Chart) : Frame := Matrix.of fun i =>
  ![(1 : Chart) i 0, (1 : Chart) i 1, y i 0, y i 1, y i 2, y i 3,
    (1 : Chart) i 2, (1 : Chart) i 3]

@[simp] theorem piv_lift (y : Chart) : piv (lift y) = 1 := by
  ext i j
  fin_cases j <;> rfl

@[simp] theorem free_lift (y : Chart) : free (lift y) = y := by
  ext i j
  fin_cases j <;> rfl

@[simp] theorem coord_lift (y : Chart) : coord (lift y) = y := by
  rw [coord, piv_lift, free_lift, inv_one, Matrix.one_mul]

theorem continuous_lift : Continuous lift := by
  apply continuous_matrix
  intro i j
  fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id.matrix_elem i 0
  · exact continuous_id.matrix_elem i 1
  · exact continuous_id.matrix_elem i 2
  · exact continuous_id.matrix_elem i 3
  · exact continuous_const
  · exact continuous_const

theorem mul_lift_coord (Y : Frame) (h : (piv Y).det ≠ 0) :
    piv Y * lift (coord Y) = Y := by
  apply frame_ext
  · rw [piv_mul_left, piv_lift, Matrix.mul_one]
  · rw [free_mul_left, free_lift, piv_mul_coord Y h]

/-- This is the first-eight-rows normalization `headBlock Z = 1` written
out so that these formulas do not require the exterior-data normalization map. -/
theorem normalized_denominator_rows {Z : Data}
    (h : Z.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1) :
    Z.submatrix ![2, 3, 4, 5] id = (1 : Mat 8 8 ℝ).submatrix fcols id := by
  rw [← h]
  ext i j
  fin_cases i <;> rfl

/-- Free-axis rows have vanishing pivot block and unit free block. -/
theorem axis_blocks :
    piv ((1 : Mat 8 8 ℝ).submatrix fcols id) = 0 ∧
      free ((1 : Mat 8 8 ℝ).submatrix fcols id) = 1 := by
  have hdisj : ∀ i j, fcols i ≠ pcols j := by decide
  have hinj : Function.Injective fcols := by
    unfold Function.Injective
    decide
  constructor
  · ext i j
    exact ite_eq_right (hdisj i j)
  · ext i j
    simp only [free, Matrix.submatrix_apply, id_eq, Matrix.one_apply, hinj.eq_iff]

/-- The physical denominator can be read off before choosing a frame chart.
There is no nonvanishing hypothesis in this identity. -/
theorem bracket_denominator (Y : Frame) {Z : Data}
    (h : Z.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1) :
    bracket Y Z ![2, 3, 4, 5] = (piv Y).det := by
  rw [bracket, normalized_denominator_rows h, det_stack_blocks, axis_blocks.1, axis_blocks.2,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem bracket_coord (Y : Frame) (Z : Data) (I : Fin 4 → Fin 10) (hp : (piv Y).det ≠ 0) :
    bracket Y Z I = (piv Y).det * bracket (lift (coord Y)) Z I := by
  rw [← bracket_mul_left, mul_lift_coord Y hp]

theorem bracket_ratio (Y : Frame) {Z : Data} (I : Fin 4 → Fin 10)
    (h : Z.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1)
    (hp : (piv Y).det ≠ 0) :
    bracket Y Z I / bracket Y Z ![2, 3, 4, 5] = bracket (lift (coord Y)) Z I := by
  rw [bracket_denominator Y h, bracket_coord Y Z I hp, mul_div_cancel_left₀ _ hp]

/-- In the normalized chart this determinant equation uses no inverses. -/
theorem bracket_lift (y : Chart) (Z : Data) (I : Fin 4 → Fin 10) :
    bracket (lift y) Z I =
      (free (Z.submatrix I id) - piv (Z.submatrix I id) * y).det := by
  rw [bracket, det_stack_pivot _ _ (by simp), piv_lift, coord_lift, Matrix.det_one, one_mul]

/-! ## Relation with row subspaces -/

/-- Real span of the four rows, without any rank assumption. -/
def rowSpace {m : ℕ} (Y : Mat 4 m ℝ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Set.range Y.row)

theorem rowSpace_le_iff {m : ℕ} {A B : Mat 4 m ℝ} :
    rowSpace A ≤ rowSpace B ↔ ∃ U : Chart, U * B = A := by
  rw [rowSpace, rowSpace, Submodule.span_le, ← range_vecMulLinear]
  constructor
  · intro h
    have h' : ∀ i, ∃ v, B.vecMulLinear v = A.row i :=
      fun i => h ⟨i, rfl⟩
    choose u hu using h'
    refine ⟨Matrix.of u, ?_⟩
    ext i j
    exact congrFun (hu i) j
  · rintro ⟨U, rfl⟩ _ ⟨i, rfl⟩
    exact ⟨U.row i, rfl⟩

theorem rowSpace_mul_left {m : ℕ} (U : Chart) (Y : Mat 4 m ℝ) (h : U.det ≠ 0) :
    rowSpace (U * Y) = rowSpace Y := by
  apply le_antisymm
  · exact rowSpace_le_iff.mpr ⟨U, rfl⟩
  · exact rowSpace_le_iff.mpr ⟨U⁻¹, Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.mpr h)⟩

theorem rowSpace_finrank_of_minor {m : ℕ} (Y : Mat 4 m ℝ) (s : Fin 4 → Fin m)
    (h : (Y.submatrix id s).det ≠ 0) : Module.finrank ℝ (rowSpace Y) = 4 := by
  rw [rowSpace, Matrix.finrank_span_range_row]
  have hl := Y.rank_submatrix_le id s
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hl
  exact le_antisymm (by simpa using Y.rank_le_card_height) hl

theorem sourceFrame_finrank {m : ℕ} {C : Mat 4 m ℝ} (hC : SourceFrame C) :
    Module.finrank ℝ (rowSpace C) = 4 := by
  obtain ⟨s, _, hs⟩ := hC.2
  exact rowSpace_finrank_of_minor C s hs.ne'

theorem rowSpace_lift_finrank (y : Chart) : Module.finrank ℝ (rowSpace (lift y)) = 4 := by
  apply rowSpace_finrank_of_minor (lift y) pcols
  change (piv (lift y)).det ≠ 0
  rw [piv_lift, Matrix.det_one]
  exact one_ne_zero

/-- Equivalence with the actual row-space condition, including both directions
of the nondegeneracy test. -/
theorem rowSpace_eq_lift_iff (Y : Frame) (y : Chart) :
    rowSpace Y = rowSpace (lift y) ↔ (piv Y).det ≠ 0 ∧ coord Y = y := by
  constructor
  · intro h
    obtain ⟨U, hu⟩ := rowSpace_le_iff.mp h.ge
    have he := congrArg piv hu
    rw [piv_mul_left, piv_lift] at he
    have hU : U.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse he
    refine ⟨Matrix.det_ne_zero_of_left_inverse he, ?_⟩
    rw [← coord_mul_left U Y hU, hu, coord_lift]
  · rintro ⟨hp, rfl⟩
    exact (congrArg rowSpace (mul_lift_coord Y hp)).symm.trans (rowSpace_mul_left _ _ hp)

theorem rowSpace_lift_injective : Function.Injective (fun y => rowSpace (lift y)) := by
  intro x y h
  exact (coord_lift x).symm.trans ((rowSpace_eq_lift_iff _ _).mp h).2

theorem image_chart_iff (Z : Data) (y : Chart) :
    (∃ C : Source, SourceFrame C ∧ rowSpace (C * Z) = rowSpace (lift y)) ↔
      ∃ C : Source, SourceFrame C ∧ (piv (C * Z)).det ≠ 0 ∧ coord (C * Z) = y := by
  simp only [rowSpace_eq_lift_iff]

/-- Right multiplication is a common linear change of ambient coordinates
on all represented row subspaces. No invertibility is needed for this direction. -/
theorem rowSpace_mul_right {m n : ℕ} {A B : Mat 4 m ℝ} (h : rowSpace A = rowSpace B)
    (R : Mat m n ℝ) : rowSpace (A * R) = rowSpace (B * R) := by
  obtain ⟨U, hU⟩ := rowSpace_le_iff.mp h.le
  obtain ⟨V, hV⟩ := rowSpace_le_iff.mp h.ge
  apply le_antisymm
  · exact rowSpace_le_iff.mpr ⟨U, by rw [← Matrix.mul_assoc, hU]⟩
  · exact rowSpace_le_iff.mpr ⟨V, by rw [← Matrix.mul_assoc, hV]⟩

/-- Normalize arbitrary external data by the inverse of an ambient basis.
The statement on the left compares the actual, unnormalized row spaces. -/
theorem original_image_chart_iff (Z : Data) (y : Chart) (B : Mat 8 8 ℝ)
    (h : B.det ≠ 0) :
    (∃ C : Source, SourceFrame C ∧ rowSpace (C * Z) = rowSpace (lift y * B)) ↔
      ∃ C : Source, SourceFrame C ∧
        (piv (C * (Z * B⁻¹))).det ≠ 0 ∧ coord (C * (Z * B⁻¹)) = y := by
  rw [← image_chart_iff]
  constructor
  · rintro ⟨C, hC, he⟩
    have hr := rowSpace_mul_right he B⁻¹
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_assoc] at hr
    exact ⟨C, hC, hr⟩
  · rintro ⟨C, hC, he⟩
    have hr := rowSpace_mul_right he B
    rw [← Matrix.mul_assoc C Z, Matrix.nonsing_inv_mul_cancel_right _ _
      (isUnit_iff_ne_zero.mpr h)] at hr
    exact ⟨C, hC, hr⟩

/-- Test membership in a graph by projecting a vector to the two blocks. -/
theorem mem_rowSpace_lift_iff (v : Fin 8 → ℝ) (y : Chart) :
    v ∈ rowSpace (lift y) ↔ (v ∘ pcols) ᵥ* y = v ∘ fcols := by
  rw [rowSpace, ← range_vecMulLinear, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    change (w ᵥ* piv (lift y)) ᵥ* y = w ᵥ* free (lift y)
    rw [piv_lift, Matrix.vecMul_one, free_lift]
  · intro h
    refine ⟨v ∘ pcols, ?_⟩
    have hvp : (v ∘ pcols) ᵥ* piv (lift y) = v ∘ pcols := by
      rw [piv_lift, Matrix.vecMul_one]
    have hvf : (v ∘ pcols) ᵥ* free (lift y) = v ∘ fcols := by rw [free_lift, h]
    funext j
    obtain ⟨j, rfl⟩ := pivotOrder.surjective j
    refine Fin.addCases (m := 4) (n := 4) (fun k => ?_) (fun k => ?_) j
    · rw [pivotOrder_piv]
      exact congrFun hvp k
    · rw [pivotOrder_free]
      exact congrFun hvf k

theorem mem_rowSpace_mul_right_iff (Y : Frame) (v : Fin 8 → ℝ)
    (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    v ᵥ* B ∈ rowSpace (Y * B) ↔ v ∈ rowSpace Y := by
  rw [rowSpace, rowSpace, ← range_vecMulLinear, ← range_vecMulLinear,
    LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    change w ᵥ* (Y * B) = v ᵥ* B at hw
    rw [← Matrix.vecMul_vecMul] at hw
    have hw' := congrArg (fun x => x ᵥ* B⁻¹) hw
    change (w ᵥ* Y ᵥ* B) ᵥ* B⁻¹ = (v ᵥ* B) ᵥ* B⁻¹ at hw'
    rw [Matrix.vecMul_vecMul (w ᵥ* Y) B B⁻¹, Matrix.vecMul_vecMul v B B⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.vecMul_one,
      Matrix.vecMul_one] at hw'
    exact ⟨w, hw'⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, (Matrix.vecMul_vecMul w Y B).symm⟩

/-- The entire central pair lies in the graph plane precisely when the
top two free rows vanish. This is an equality of actual subspaces, in
the original ambient basis. -/
theorem contains_central_iff (y : Chart) (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    Submodule.span ℝ (Set.range (fun i : Fin 2 => B.row (i.castAdd 6))) ≤
      rowSpace (lift y * B) ↔ ∀ i : Fin 2, y (i.castAdd 2) = 0 := by
  rw [Submodule.span_le, Set.range_subset_iff]
  apply forall_congr'
  intro i
  let v := (1 : Mat 8 8 ℝ).row (i.castAdd 6)
  have hv : v ᵥ* B = B.row (i.castAdd 6) := by
    change ((1 : Mat 8 8 ℝ) * B).row _ = _
    rw [Matrix.one_mul]
  have hvp : v ∘ pcols = (1 : Chart).row (i.castAdd 2) := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hvf : v ∘ fcols = 0 := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  change B.row (i.castAdd 6) ∈ rowSpace (lift y * B) ↔ y.row (i.castAdd 2) = 0
  rw [← hv, mem_rowSpace_mul_right_iff (lift y) v B h, mem_rowSpace_lift_iff, hvp, hvf,
    ← Matrix.row_mul_eq_vecMul_row, Matrix.one_mul]

end Boundary.Pivot
