import Boundary.Affine
import Boundary.Generic
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# A consequence required of every proposed positive geometry

A graph chart is specified by a basis and a choice of the pivot labels.
The graph matrix is on the right of the row frame. The region explicitly
quantifies over all source representatives with nonnegative ordered maximal
minors and at least one nonzero minor. No extra condition is imposed on
singular real points of a recursive component.

This tests A.1 and P1 on affine charts. It is a necessary condition only.
There is no rational-form or orientation predicate in this file.
-/

noncomputable section

namespace Boundary
open Affine

variable {k n : ℕ}

abbrev Index (k : ℕ) := Fin k × Fin 4

/-- Positions of the identity and free columns of the graph representative. -/
abbrev Positions (k : ℕ) := Fin (k + 4) ≃ Fin k ⊕ Fin 4

def graphFrameIn (e : Positions k) (x : Point (Index k)) : Mat k (k + 4) ℝ :=
  (Matrix.fromCols (1 : Mat k k ℝ) (Matrix.of fun i j => x (i,j))).submatrix id e

def spanRows {d : ℕ} (Y : Mat k d ℝ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range Y.row)

/-- Part of the image lying in a chart of the target. The basis `B` occurs
on the target side only. -/
def chartImage (Z : Mat n (k + 4) ℝ) (B : Mat (k + 4) (k + 4) ℝ)
    (e : Positions k) : Set (Point (Index k)) :=
  {x | ∃ C : Mat k n ℝ, SourceFrame C ∧
    spanRows (C * Z) = spanRows (graphFrameIn e x * B)}

/-- A local necessary consequence of ABL §2.1 and A.1 at every admissible
size. `Required` takes the complex Zariski closure after the real boundary
and tests all its codimension-one irreducible components. -/
def Necessary (k n : ℕ) (Z : Mat n (k + 4) ℝ) : Prop :=
  ∀ (B : Mat (k + 4) (k + 4) ℝ), B.det ≠ 0 → ∀ e : Positions k,
    Required (4 * k) (⟨⊥, Ideal.isPrime_bot⟩ : Variety (Index k)) (chartImage Z B e)

/-- The Atlas quantifiers, applied to the necessary consequence. -/
def GenericRecursion : Prop := EverySize Necessary

/-- Transfer to any property with a proved implication to the tested
recursion. There is no assertion that a formalization of ABL P2 exists. -/
theorem GenericRecursion.of_everySize {P : ∀ k n : ℕ, Mat n (k + 4) ℝ → Prop}
    (h : EverySize P)
    (himp : ∀ k n, 1 ≤ k → k + 4 ≤ n →
      ∀ Z : Mat n (k + 4) ℝ, Positive Z → P k n Z → Necessary k n Z) :
    GenericRecursion := by
  intro k n hk hn
  obtain ⟨U,hU,hu,hP⟩ := h k n hk hn
  exact ⟨U,hU,hu,fun Z hZ hz => himp k n hk hn Z hz (hP Z hZ hz)⟩

end Boundary
