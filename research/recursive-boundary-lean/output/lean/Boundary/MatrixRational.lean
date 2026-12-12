import Boundary.Rational
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix operations in affine rational coordinates

All parameters lie in a specified set. Square inverses require exactly the
nonvanishing of the determinant there. Finite sums, products and submatrices
need no rank hypotheses.
-/

noncomputable section

namespace Boundary.Affine.RatOn

open Matrix

variable {ι : Type} {S : Set (Point ι)}
variable {l m n : Type*}

theorem vecMul [Fintype m] {v : Point ι → m → ℝ} {A : Point ι → Matrix m n ℝ}
    (hv : ∀ i, RatOn S (fun x => v x i)) (hA : ∀ i j, RatOn S (fun x => A x i j))
    (j : n) : RatOn S (fun x => (v x ᵥ* A x) j) :=
  sum (F := fun x i => v x i * A x i j) Finset.univ fun i _ => (hv i).mul (hA i j)

theorem mulVec [Fintype n] {A : Point ι → Matrix m n ℝ} {v : Point ι → n → ℝ}
    (hA : ∀ i j, RatOn S (fun x => A x i j)) (hv : ∀ j, RatOn S (fun x => v x j))
    (i : m) : RatOn S (fun x => (A x *ᵥ v x) i) :=
  sum (F := fun x j => A x i j * v x j) Finset.univ fun j _ => (hA i j).mul (hv j)

theorem matrix_mul [Fintype m] {A : Point ι → Matrix l m ℝ} {B : Point ι → Matrix m n ℝ}
    (hA : ∀ i j, RatOn S (fun x => A x i j)) (hB : ∀ j k, RatOn S (fun x => B x j k))
    (i : l) (k : n) : RatOn S (fun x => (A x * B x) i k) :=
  sum (F := fun x j => A x i j * B x j k) Finset.univ fun j _ => (hA i j).mul (hB j k)

theorem matrix_submatrix {l' m' : Type*} {A : Point ι → Matrix l m ℝ}
    (hA : ∀ i j, RatOn S (fun x => A x i j)) (u : l' → l) (v : m' → m)
    (i : l') (j : m') : RatOn S (fun x => (A x).submatrix u v i j) :=
  hA (u i) (v j)

variable [Fintype n] [DecidableEq n] {A : Point ι → Matrix n n ℝ}

theorem matrix_det (hA : ∀ i j, RatOn S (fun x => A x i j)) :
    RatOn S (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  refine sum (F := fun x (σ : Equiv.Perm n) =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A x (σ i) i) Finset.univ fun σ _ => ?_
  exact (const _).mul (prod (F := fun x i => A x (σ i) i) Finset.univ
    fun i _ => hA (σ i) i)

theorem matrix_adjugate (hA : ∀ i j, RatOn S (fun x => A x i j))
    (i j : n) : RatOn S (fun x => (A x).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply matrix_det (A := fun x => (A x).updateRow j (Pi.single i 1))
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, if_pos ha]
    exact const _
  · simp only [Matrix.updateRow_apply, if_neg ha]
    exact hA a b

theorem matrix_inv (hA : ∀ i j, RatOn S (fun x => A x i j))
    (h : ∀ x ∈ S, (A x).det ≠ 0) (i j : n) :
    RatOn S (fun x => (A x)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((matrix_det (A := A) hA).inv h).mul (matrix_adjugate (A := A) hA i j)

end Boundary.Affine.RatOn
