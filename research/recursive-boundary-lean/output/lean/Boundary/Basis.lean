import Boundary.Stack
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The graph chart with pivot columns 1, 2, 7, 8

Reorder the eight columns by two three-cycles. The sign is positive, so a
Schur complement expresses every stacked bracket in this chart without a
sign correction. The graph coordinates are invariant under a change of frame.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix Equiv

attribute [local irreducible] Matrix.det

/-- Pivot columns in the basis of the first eight external rows. -/
def pcols : Fin 4 → Fin 8 := ![0, 1, 6, 7]

/-- Free columns in increasing order. -/
def fcols : Fin 4 → Fin 8 := ![2, 3, 4, 5]

def piv (Y : Frame) : Chart := Y.submatrix id pcols

def free (Y : Frame) : Chart := Y.submatrix id fcols

/-- Standard graph coordinate matrix, used on the nonzero pivot locus. -/
def coord (Y : Frame) : Chart := (piv Y)⁻¹ * free Y

@[simp] theorem piv_mul_left (U : Chart) (Y : Frame) : piv (U * Y) = U * piv Y := rfl

@[simp] theorem free_mul_left (U : Chart) (Y : Frame) : free (U * Y) = U * free Y := rfl

theorem coord_mul_left (U : Chart) (Y : Frame) (h : U.det ≠ 0) :
    coord (U * Y) = coord Y := by
  rw [coord, piv_mul_left, free_mul_left, Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h), coord]

theorem piv_mul_coord (Y : Frame) (h : (piv Y).det ≠ 0) :
    piv Y * coord Y = free Y :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)

theorem continuous_piv : Continuous piv :=
  continuous_id.matrix_submatrix id pcols

theorem continuous_free : Continuous free :=
  continuous_id.matrix_submatrix id fcols

theorem continuousAt_coord {Y : Frame} (h : (piv Y).det ≠ 0) : ContinuousAt coord Y := by
  have hi : ContinuousAt Inv.inv (piv Y) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)
  have hc : ContinuousAt (fun X : Frame => (piv X)⁻¹) Y :=
    ContinuousAt.comp' (f := piv) (g := Inv.inv) (x := Y) hi continuous_piv.continuousAt
  exact ContinuousAt.mul (f := fun X : Frame => (piv X)⁻¹) (g := free) hc
    (continuous_free.continuousAt (x := Y))

/-- The permutation lists pivot columns first and free columns last. -/
def pivotOrder : Perm (Fin 8) :=
  swap 2 4 * swap 2 6 * swap 3 5 * swap 3 7

theorem pivotOrder_sign : Perm.sign pivotOrder = 1 := by
  simp only [pivotOrder, Perm.sign_mul, Perm.sign_swap (by decide : (2 : Fin 8) ≠ 4),
    Perm.sign_swap (by decide : (2 : Fin 8) ≠ 6), Perm.sign_swap (by decide : (3 : Fin 8) ≠ 5),
    Perm.sign_swap (by decide : (3 : Fin 8) ≠ 7)]
  decide

theorem pivotOrder_piv : ∀ i : Fin 4, pivotOrder (Fin.castAdd 4 i) = pcols i := by decide

theorem pivotOrder_free : ∀ i : Fin 4, pivotOrder (Fin.natAdd 4 i) = fcols i := by decide

theorem det_stack_blocks (Y L : Frame) :
    (stack Y L).det = (Matrix.fromBlocks (piv Y) (free Y) (piv L) (free L)).det := by
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv (m := 4) (n := 4)
  have hb : ((stack Y L).submatrix id pivotOrder).submatrix e e =
      Matrix.fromBlocks (piv Y) (free Y) (piv L) (free L) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change stack Y L (Fin.castAdd 4 i) (pivotOrder (Fin.castAdd 4 j)) = Y i (pcols j)
      rw [stack_castAdd, pivotOrder_piv]
    · change stack Y L (Fin.castAdd 4 i) (pivotOrder (Fin.natAdd 4 j)) = Y i (fcols j)
      rw [stack_castAdd, pivotOrder_free]
    · change stack Y L (Fin.natAdd 4 i) (pivotOrder (Fin.castAdd 4 j)) = L i (pcols j)
      rw [stack_natAdd, pivotOrder_piv]
    · change stack Y L (Fin.natAdd 4 i) (pivotOrder (Fin.natAdd 4 j)) = L i (fcols j)
      rw [stack_natAdd, pivotOrder_free]
  rw [← hb, Matrix.det_submatrix_equiv_self, Matrix.det_permute', pivotOrder_sign]
  simp

/-- A stacked bracket reduces to the determinant of the images of the rows
of `L` modulo the graph of `coord Y`, multiplied by the orientation factor. -/
theorem det_stack_pivot (Y L : Frame) (h : (piv Y).det ≠ 0) :
    (stack Y L).det = (piv Y).det * (free L - piv L * coord Y).det := by
  let _ : Invertible (piv Y) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h)
  rw [det_stack_blocks, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc,
    coord]

theorem det_stack_pivot_ne_iff (Y L : Frame) (h : (piv Y).det ≠ 0) :
    (stack Y L).det ≠ 0 ↔ (free L - piv L * coord Y).det ≠ 0 := by
  rw [det_stack_pivot Y L h, mul_ne_zero_iff]
  exact and_iff_right h

/-- Separate equality of pivot and free columns is equality of frames. -/
theorem frame_ext {Y L : Frame} (hp : piv Y = piv L) (hf : free Y = free L) : Y = L := by
  ext i j
  obtain ⟨j, rfl⟩ := pivotOrder.surjective j
  refine Fin.addCases (m := 4) (n := 4) (fun k => ?_) (fun k => ?_) j
  · rw [pivotOrder_piv]
    exact congrArg (fun A : Chart => A i k) hp
  · rw [pivotOrder_free]
    exact congrArg (fun A : Chart => A i k) hf

/-- Two frames with the same graph coordinate and nonzero pivots differ
by an invertible change of basis. -/
theorem coord_eq_iff {Y L : Frame} (hY : (piv Y).det ≠ 0) (hL : (piv L).det ≠ 0) :
    coord Y = coord L ↔ ∃ U : Chart, U.det ≠ 0 ∧ U * Y = L := by
  constructor
  · intro h
    refine ⟨piv L * (piv Y)⁻¹, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_ne_zero hL (inv_ne_zero hY)
    · apply frame_ext
      · rw [piv_mul_left, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hY)]
      · rw [free_mul_left, Matrix.mul_assoc]
        exact (congrArg (piv L * ·) h).trans (piv_mul_coord L hL)
  · rintro ⟨U, hU, rfl⟩
    exact (coord_mul_left U Y hU).symm

end Boundary.Pivot
