import Boundary.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

/-!
# Recovery of four rows from graph coordinates

Split each row into its four pivot and four free entries. The four
coefficients of each row vary independently in a fixed affine space.
The graph equation is linear in these coefficients when the graph is fixed.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix

/-- For row `i`, the fixed vector is `(bP i, bF i)` and the direction
vectors are the four rows of the paired matrices `LP i` and `LF i`. -/
structure Family where
  bP : Chart
  bF : Chart
  LP : Fin 4 → Chart
  LF : Fin 4 → Chart

namespace Family

variable (A : Family)

/-- Pivot block of the row frame. -/
def P (u : Chart) : Chart := Matrix.of fun i => A.bP i + u i ᵥ* A.LP i

/-- Free block of the row frame. -/
def F (u : Chart) : Chart := Matrix.of fun i => A.bF i + u i ᵥ* A.LF i

/-- Coefficient matrix for row `i` of the inverse problem. -/
def M (y : Chart) (i : Fin 4) : Chart := A.LF i - A.LP i * y

def forward (u : Chart) : Chart := (A.P u)⁻¹ * A.F u

def inverse (y : Chart) : Chart :=
  Matrix.of fun i => (A.bP i ᵥ* y - A.bF i) ᵥ* (A.M y i)⁻¹

def Good (u : Chart) : Prop :=
  (A.P u).det ≠ 0 ∧ ∀ i, (A.M (A.forward u) i).det ≠ 0

def Target (y : Chart) : Prop :=
  (A.P (A.inverse y)).det ≠ 0 ∧ ∀ i, (A.M y i).det ≠ 0

theorem P_row (u : Chart) (i : Fin 4) :
    A.P u i = A.bP i + u i ᵥ* A.LP i := rfl

theorem F_row (u : Chart) (i : Fin 4) :
    A.F u i = A.bF i + u i ᵥ* A.LF i := rfl

theorem inverse_row (y : Chart) (i : Fin 4) :
    A.inverse y i = (A.bP i ᵥ* y - A.bF i) ᵥ* (A.M y i)⁻¹ := rfl

/-- The linear system for each row, without any invertibility hypotheses. -/
theorem row_equation (u y : Chart) (i : Fin 4) :
    (A.P u * y) i = A.F u i ↔
      u i ᵥ* A.M y i = A.bP i ᵥ* y - A.bF i := by
  rw [mul_apply_eq_vecMul, P_row, F_row, add_vecMul, M, vecMul_sub, vecMul_vecMul,
    sub_eq_sub_iff_add_eq_add]
  simp only [add_comm, eq_comm]

theorem graph_equation {u : Chart} (h : (A.P u).det ≠ 0) :
    A.P u * A.forward u = A.F u :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)

theorem recover {u y : Chart} (he : A.P u * y = A.F u)
    (hm : ∀ i, (A.M y i).det ≠ 0) : A.inverse y = u := by
  ext i j
  have hi := (A.row_equation u y i).mp (congrArg (fun B : Chart => B i) he)
  rw [inverse_row, ← hi, vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm i)),
    vecMul_one]

theorem inverse_equation {y : Chart} (hm : ∀ i, (A.M y i).det ≠ 0) :
    A.P (A.inverse y) * y = A.F (A.inverse y) := by
  ext i j
  suffices h : (A.P (A.inverse y) * y) i = A.F (A.inverse y) i from congrFun h j
  apply (A.row_equation _ _ _).mpr
  rw [inverse_row, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hm i)), vecMul_one]

theorem inverse_forward {u : Chart} (h : A.Good u) : A.inverse (A.forward u) = u :=
  A.recover (A.graph_equation h.1) h.2

theorem forward_inverse {y : Chart} (h : A.Target y) : A.forward (A.inverse y) = y := by
  unfold forward
  rw [← A.inverse_equation h.2, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h.1)]

theorem target_forward {u : Chart} (h : A.Good u) : A.Target (A.forward u) :=
  ⟨by rw [A.inverse_forward h]; exact h.1, h.2⟩

theorem good_inverse {y : Chart} (h : A.Target y) : A.Good (A.inverse y) :=
  ⟨h.1, by rw [A.forward_inverse h]; exact h.2⟩

theorem forward_injOn : Set.InjOn A.forward {u | A.Good u} := by
  intro u hu v hv he
  exact (A.inverse_forward hu).symm.trans ((congrArg A.inverse he).trans (A.inverse_forward hv))

end Family
end Boundary.Pivot
