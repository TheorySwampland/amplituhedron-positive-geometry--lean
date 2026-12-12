import Boundary.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Stacking four-row frames and physical brackets -/

noncomputable section

namespace Boundary

/-- Place the rows of `B` after the rows of `A`, preserving both orders. -/
def stack {m : ℕ} {K : Type} (A B : Mat 4 m K) : Mat 8 m K :=
  (Matrix.fromRows A B).submatrix (finSumFinEquiv (m := 4) (n := 4)).symm id

/-- The bracket of a frame with four labelled external rows. -/
def bracket (Y : Frame) (Z : Data) (I : Fin 4 → Fin 10) : ℝ :=
  (stack Y (Z.submatrix I id)).det

/-- Two disjoint adjacent pairs without wrapping around the cyclic order. -/
def TwoPairs (I : Fin 4 → Fin 10) : Prop :=
  StrictMono I ∧ (I 1).val = (I 0).val + 1 ∧ (I 3).val = (I 2).val + 1

@[simp] lemma stack_castAdd {m : ℕ} {K : Type} (A B : Mat 4 m K)
    (i : Fin 4) (j : Fin m) : stack A B (Fin.castAdd 4 i) j = A i j := by
  exact congrArg (fun k : Fin 4 ⊕ Fin 4 => Matrix.fromRows A B k j)
    (finSumFinEquiv_symm_apply_castAdd (n := 4) i)

@[simp] lemma stack_natAdd {m : ℕ} {K : Type} (A B : Mat 4 m K)
    (i : Fin 4) (j : Fin m) : stack A B (Fin.natAdd 4 i) j = B i j := by
  exact congrArg (fun k : Fin 4 ⊕ Fin 4 => Matrix.fromRows A B k j)
    (finSumFinEquiv_symm_apply_natAdd (m := 4) i)

lemma map_stack {m : ℕ} {K L : Type} (A B : Mat 4 m K) (f : K → L) :
    (stack A B).map f = stack (A.map f) (B.map f) := by
  ext i j
  refine Fin.addCases (m := 4) (n := 4) (fun u => ?_) (fun u => ?_) i <;>
    simp only [Matrix.map_apply, stack_castAdd, stack_natAdd]

lemma stack_mul {m n : ℕ} {K : Type} [Semiring K]
    (A B : Mat 4 m K) (P : Mat m n K) :
    stack A B * P = stack (A * P) (B * P) := by
  unfold stack
  rw [← Matrix.fromRows_mul]
  rfl

/-- Only the first four rows change frame. -/
lemma det_stack_mul_left {K : Type} [CommRing K] (U : Mat 4 4 K) (A B : Mat 4 8 K) :
    (stack (U * A) B).det = U.det * (stack A B).det := by
  let e : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv (m := 4) (n := 4)).symm
  let D := Matrix.fromBlocks U (0 : Mat 4 4 K) (0 : Mat 4 4 K) (1 : Mat 4 4 K)
  have h : stack (U * A) B = D.submatrix e e * stack A B := by
    change _ = D.submatrix e e * (Matrix.fromRows A B).submatrix e id
    rw [Matrix.submatrix_mul_equiv]
    simp only [D, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.one_mul,
      add_zero, zero_add]
    rfl
  rw [h, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
  simp only [D, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

lemma bracket_mul_left (U : Chart) (Y : Frame) (Z : Data) (I : Fin 4 → Fin 10) :
    bracket (U * Y) Z I = U.det * bracket Y Z I :=
  det_stack_mul_left U Y (Z.submatrix I id)

end Boundary
