import Boundary.Chart
import Boundary.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reflection across the first central coordinate

On the chart with pivots 1, 2, 7, 8 the reflection of the first ambient
coordinate negates the first free row. It fixes every plane containing the
central pair. In any affine family with first direction the first ambient
coordinate, a change in that direction realizes the reflection, preserving
every other parameter. This also preserves the whole domain of recovery.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix Filter Topology

attribute [local irreducible] Matrix.det

def reflectionSigns : Fin 4 → ℝ := ![-1, 1, 1, 1]
def reflectionMatrix : Chart := diagonal reflectionSigns

/-- The action in the sixteen real coordinates of the graph chart. -/
def reflect (y : Coord) : Coord := fun ij => reflectionSigns ij.1 * y ij

theorem continuous_reflect : Continuous reflect :=
  continuous_pi fun ij => continuous_const.mul (continuous_apply ij)

theorem reflect_central {y : Coord} (h : central y) : reflect y = y := by
  funext ⟨i,j⟩
  have hz : y (0,j) = 0 := congrFun (h 0) j
  fin_cases i <;> simp [reflect, reflectionSigns, hz]

theorem reflectionMatrix_det : reflectionMatrix.det = -1 := by
  simp [reflectionMatrix, reflectionSigns, det_diagonal, Fin.prod_univ_four]

theorem reflectionMatrix_inv : reflectionMatrix⁻¹ = reflectionMatrix := by
  apply Matrix.inv_eq_left_inv
  rw [reflectionMatrix, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    fin_cases i <;> simp [reflectionSigns]
  · simp [hij]

/-- The first row of the pair of blocks is the first pivot axis. -/
def FirstAxis (P F : Chart) : Prop :=
  (∀ j, P 0 j = if j = 0 then 1 else 0) ∧ (∀ j, F 0 j = 0)

/-- If the first row of a block frame is the reflected central axis,
the determinant after graph elimination changes sign. This statement
also allows the remaining rows to have components along that axis. -/
theorem det_reflected_residual {P F : Chart} (h : FirstAxis P F) (y : Chart) :
    (F - P * (reflectionMatrix * y)).det = -(F - P * y).det := by
  let v : Fin 4 → ℝ := fun i => -2 * P i 0
  let w : Fin 4 → ℝ := ![1, 0, 0, 0]
  let L : Chart := 1 + replicateCol Unit v * replicateRow Unit w
  have hd : L.det = -1 := by
    dsimp only [L]
    rw [det_one_add_replicateCol_mul_replicateRow]
    norm_num [dotProduct, Fin.sum_univ_four, v, w, h.1]
  have hl (A : Chart) (i j : Fin 4) : (L * A) i j = A i j - 2 * P i 0 * A 0 j := by
    dsimp only [L]
    rw [Matrix.add_mul, Matrix.one_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fintype.sum_unique, v, w] <;> ring
  have he : F - P * (reflectionMatrix * y) = L * (F - P * y) := by
    ext i j
    rw [hl, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, h.2]
    simp [Matrix.mul_apply, Fin.sum_univ_four, h.1, reflectionMatrix, reflectionSigns,
      Matrix.diagonal_apply] <;> ring
  rw [he, Matrix.det_mul, hd, neg_one_mul]

namespace Family

/-- Correcting by the *actual* first entry includes the offset from the
fixed part of each row as well as those from its other directions. -/
def reflectedParameter (A : Family) (u : Chart) : Chart :=
  u.updateCol 0 (fun i => u i 0 - 2 * A.P u i 0)

theorem reflectedParameter_unchanged (A : Family) (u : Chart)
    (i j : Fin 4) (h : j ≠ 0) : A.reflectedParameter u i j = u i j := by
  simp [reflectedParameter, Matrix.updateCol_apply, h]

theorem P_reflectedParameter {A : Family} (h : ∀ i, FirstAxis (A.LP i) (A.LF i))
    (u : Chart) : A.P (A.reflectedParameter u) = A.P u * reflectionMatrix := by
  ext i j
  rw [reflectionMatrix, Matrix.mul_diagonal, P_row, P_row]
  fin_cases j <;>
    simp [reflectedParameter, Matrix.updateCol_apply, vecMul, dotProduct, Fin.sum_univ_four,
      reflectionSigns, P_row, (h i).1] <;> ring

theorem F_reflectedParameter {A : Family} (h : ∀ i, FirstAxis (A.LP i) (A.LF i))
    (u : Chart) : A.F (A.reflectedParameter u) = A.F u := by
  ext i j
  rw [F_row, F_row]
  simp [reflectedParameter, Matrix.updateCol_apply, vecMul, dotProduct, Fin.sum_univ_four,
    (h i).2]

theorem forward_reflectedParameter {A : Family} (h : ∀ i, FirstAxis (A.LP i) (A.LF i))
    (u : Chart) : A.forward (A.reflectedParameter u) = reflectionMatrix * A.forward u := by
  rw [forward, P_reflectedParameter h, F_reflectedParameter h, Matrix.mul_inv_rev,
    reflectionMatrix_inv, Matrix.mul_assoc, forward]

theorem Good.reflected {A : Family} {u : Chart} (hu : A.Good u)
    (h : ∀ i, FirstAxis (A.LP i) (A.LF i)) : A.Good (A.reflectedParameter u) := by
  constructor
  · rw [P_reflectedParameter h, Matrix.det_mul, reflectionMatrix_det]
    exact mul_ne_zero hu.1 (neg_ne_zero.mpr one_ne_zero)
  · intro i
    rw [forward_reflectedParameter h, M, det_reflected_residual (h i)]
    exact neg_ne_zero.mpr (hu.2 i)

end Family

/-- A reflected point of the same real variety, outside the region, near
each point of a dense family prevents any fixed limit from being interior. -/
theorem boundary_of_reflected {P : Affine.Variety Idx} {S T : Set Coord} {p : Coord}
    (hp : central p) (hc : p ∈ closure T) (hS : IsClosed S) (hT : T ⊆ S)
    (hout : ∀ y ∈ T, reflect y ∈ Affine.realLocus P ∧ reflect y ∉ S) :
    p ∈ Affine.boundary P S := by
  refine ⟨closure_minimal hT hS hc, ?_⟩
  intro hi
  have ht : Tendsto reflect (𝓝 p) (𝓝 p) := by
    simpa only [reflect_central hp] using continuous_reflect.tendsto p
  have he : ∀ᶠ y in 𝓝 p, y ∈ Affine.realLocus P → y ∈ S :=
    eventually_nhdsWithin_iff.mp hi.2
  obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    (ht.eventually he)).exists
  exact (hout y hy).2 (hy' (hout y hy).1)

end Boundary.Pivot
