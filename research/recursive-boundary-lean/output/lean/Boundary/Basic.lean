import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Nullstellensatz

/-! # Ordered external data, source frames and the graph chart -/

noncomputable section

namespace Boundary

abbrev Mat (n m : ℕ) (K : Type) := Matrix (Fin n) (Fin m) K
abbrev Data := Mat 10 8 ℝ
abbrev Source := Mat 4 10 ℝ
abbrev Frame := Mat 4 8 ℝ
abbrev Chart := Mat 4 4 ℝ

def Positive {n m : ℕ} (Z : Mat n m ℝ) : Prop :=
  ∀ s : Fin m → Fin n, StrictMono s → 0 < (Z.submatrix s id).det

def Nonnegative {k n : ℕ} (C : Mat k n ℝ) : Prop :=
  ∀ s : Fin k → Fin n, StrictMono s → 0 ≤ (C.submatrix id s).det

/-- Requiring a positive minor excludes rank-deficient representatives. -/
def SourceFrame {k n : ℕ} (C : Mat k n ℝ) : Prop :=
  Nonnegative C ∧ ∃ s : Fin k → Fin n, StrictMono s ∧ 0 < (C.submatrix id s).det

/-- First eight standard basis rows, then the two rows in the review. -/
def sample : Data := Matrix.of fun i j =>
  if h : i.val < 8 then (if i.val = j.val then 1 else 0)
  else (-1 : ℝ) ^ (j.val + 1) * ((18 : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 1)

end Boundary
