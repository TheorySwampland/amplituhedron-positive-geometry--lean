import Boundary.Reflection
import Boundary.Factor
import Boundary.RowFamily
import Boundary.Flatten

/-!
# An excluded side inside the same third complex component

Reflecting one central coordinate negates each bracket on the pivot chart.
A strictly opened fourth wall has positive fourth bracket. Reflection takes
it outside the image of *every* nonnegative source, but stays in the
unrestricted parameter slice that defines the third component. Continuity
at a fixed point then detects its relative Euclidean boundary.
-/

noncomputable section

open Matrix

namespace Boundary.Pivot

attribute [local irreducible] Matrix.det Matrix.inv Positive

variable {M : Data}

/-- The row labelled 1 is the first coordinate axis in the normalized basis. -/
theorem axis_of_label_one
    (hM : M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1)
    {I : Fin 4 → Fin 10} (hI : I 0 = 0) :
    FirstAxis (piv (M.submatrix I id)) (free (M.submatrix I id)) := by
  have h0 (j : Fin 8) : M 0 j = if (0 : Fin 8) = j then 1 else 0 := by
    have hh := congrArg (fun T : Mat 8 8 ℝ => T 0 j) hM
    exact hh.trans (Matrix.one_apply _ _)
  constructor
  · intro j
    simp only [piv, Matrix.submatrix_apply, id_eq, hI, h0]
    fin_cases j <;> rfl
  · intro j
    simp only [free, Matrix.submatrix_apply, id_eq, hI, h0]
    fin_cases j <;> rfl

theorem reflect_flatten (y : Chart) :
    reflect (flatten y) = flatten (reflectionMatrix * y) := by
  funext ⟨i,j⟩
  exact (Matrix.diagonal_mul reflectionSigns y i j).symm

theorem unflatten_reflect (y : Coord) :
    unflatten (reflect y) = reflectionMatrix * unflatten y := by
  simpa only [flatten_unflatten, unflatten_flatten] using
    congrArg unflatten (reflect_flatten (unflatten y))

theorem reflect_forward
    (hM : M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1)
    {u : Chart} (hu : (rowFamily M).Good u) :
    ∃ v : Chart, (rowFamily M).Good v ∧ (∀ i, v i (opening i) = u i (opening i)) ∧
      reflect (flatten ((rowFamily M).forward u)) = flatten ((rowFamily M).forward v) := by
  have ha (i : Fin 4) : FirstAxis ((rowFamily M).LP i) ((rowFamily M).LF i) :=
    axis_of_label_one hM (I := rowLabels i) (by fin_cases i <;> rfl)
  refine ⟨(rowFamily M).reflectedParameter u, hu.reflected ha, ?_, ?_⟩
  · intro i
    exact (rowFamily M).reflectedParameter_unchanged u i (opening i)
      (by fin_cases i <;> decide)
  · rw [reflect_flatten, Family.forward_reflectedParameter ha]

/-- The chart determinant changes sign for each of the four physical walls. -/
theorem bracket_reflect
    (hM : M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1)
    (y : Coord) (i : Fin 4) :
    bracket (lift (unflatten (reflect y))) M (wallLabels i) =
      -bracket (lift (unflatten y)) M (wallLabels i) := by
  rw [bracket_lift, bracket_lift, unflatten_reflect]
  exact det_reflected_residual (axis_of_label_one hM (I := wallLabels i) rfl) _

/-- A point of the full row-space image satisfies each wall inequality
when represented by the normalized pivot frame. -/
theorem bracket_lift_nonneg
    (hM : M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1) (hp : Positive M)
    {y : Coord}
    (hy : ∃ C : Source, SourceFrame C ∧ rowSpace (C * M) = rowSpace (lift (unflatten y)))
    (i : Fin 4) : 0 ≤ bracket (lift (unflatten y)) M (wallLabels i) := by
  obtain ⟨C, hC, he⟩ := hy
  obtain ⟨V, hV⟩ := rowSpace_le_iff.mp he.ge
  have hb := bracket_mul_nonneg hp hC.1 (wallLabels_pairs i) denominatorLabels_pairs V
  rw [hV, denominatorLabels, bracket_denominator _ hM, piv_lift, Matrix.det_one, mul_one] at hb
  exact hb

theorem reflect_excluded
    (hM : M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1) (hp : Positive M)
    {a b x t : Fin 4 → ℝ} (h : StrictCore a b x) (ht : ∀ j, 0 ≤ t j)
    {i : Fin 4} (hi : 0 < t i) :
    ¬ ∃ C : Source, SourceFrame C ∧ rowSpace (C * M) =
      rowSpace (lift (unflatten (reflect (flatten (coord (openSource a b x t * M)))))) := by
  have hd := bracket_openSource_denominator hp h ht
  have hn := bracket_openSource_pos hp h ht i hi
  have hpiv : (piv (openSource a b x t * M)).det ≠ 0 := by
    rw [denominatorLabels, bracket_denominator _ hM] at hd
    exact hd.ne'
  have hpos := div_pos hn hd
  rw [denominatorLabels, bracket_ratio _ _ hM hpiv] at hpos
  intro hc
  have hnon := bracket_lift_nonneg hM hp
    (y := reflect (flatten (coord (openSource a b x t * M)))) hc i
  rw [bracket_reflect hM, unflatten_flatten] at hnon
  exact (not_lt_of_ge hnon) (neg_neg_of_pos hpos)

/-- A reflection of a strict point on the third wall is outside the full
real image and is represented in the same unrestricted parameter slice.
The reflected first column need not be positive. -/
theorem reflect_third
    (hM : M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1) (hp : Positive M)
    {a b x : Fin 4 → ℝ} (h : StrictCore a b x) {t : ℝ} (ht : 0 < t) :
    let y := flatten (coord (openSource a b x ![0, 0, 0, t] * M))
    (¬ ∃ C : Source, SourceFrame C ∧
      rowSpace (C * M) = rowSpace (lift (unflatten (reflect y)))) ∧
    ∃ v : Chart, (rowFamily M).Good v ∧ (∀ i : Fin 4, i < 3 → v i (opening i) = 0) ∧
      reflect y = flatten ((rowFamily M).forward v) := by
  let s : Fin 4 → ℝ := ![0, 0, 0, t]
  have hs (i : Fin 4) : 0 ≤ s i := by fin_cases i <;> simp [s, ht.le]
  refine ⟨reflect_excluded hM hp h hs (i := 3) ht, ?_⟩
  have hu : (rowFamily M).Good (param a b x s) :=
    rowFamily_good hp hM (param_mem_strict h s)
      (fun i => (param_opening_nonneg_iff h s i).mpr (hs i))
  obtain ⟨v, hv, hop, he⟩ := reflect_forward hM hu
  refine ⟨v, hv, ?_, ?_⟩
  · intro i hi
    rw [hop, param_opening_zero_iff h]
    fin_cases i <;> first | rfl | exact (lt_irrefl _ hi).elim
  · change reflect (flatten (coord (openSource a b x s * M))) = _
    rw [openSource_eq_scale a b x s h.hx, Matrix.mul_assoc, coord_mul_left _ _ (scale_det_pos h.hx).ne',
      ← rowFamily_forward]
    exact he

/-- The exterior-side argument at a central limit point of a family `T`.
The polynomial continuation input is exactly the inclusion of the unrestricted
third parameter slice in the real locus. The real-side inputs are independent. -/
theorem boundary_of_third
    (hM : M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1) (hp : Positive M)
    {P : Affine.Variety Idx} {S T : Set Coord} {p : Coord}
    (hcen : central p) (hcl : p ∈ closure T) (hS : IsClosed S) (hT : T ⊆ S)
    (hreal : ∀ y ∈ S, ∃ C : Source, SourceFrame C ∧
      rowSpace (C * M) = rowSpace (lift (unflatten y)))
    (hpoint : ∀ y ∈ T, ∃ (a b x : Fin 4 → ℝ) (t : ℝ), StrictCore a b x ∧ 0 < t ∧
      (piv (openSource a b x ![0,0,0,t] * M)).det ≠ 0 ∧
      y = flatten (coord (openSource a b x ![0,0,0,t] * M)))
    (hslice : ∀ v : Chart, (rowFamily M).Good v →
      (∀ i : Fin 4, i < 3 → v i (opening i) = 0) →
      flatten ((rowFamily M).forward v) ∈ Affine.realLocus P) :
    p ∈ Affine.boundary P S := by
  apply boundary_of_reflected hcen hcl hS hT
  intro y hy
  obtain ⟨a, b, x, t, h, ht, _, rfl⟩ := hpoint y hy
  obtain ⟨hnot, v, hv, hv', he⟩ := reflect_third hM hp h ht
  refine ⟨?_, fun hmem => hnot (hreal _ hmem)⟩
  rw [he]
  exact hslice v hv hv'

end Boundary.Pivot
