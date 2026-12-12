import Boundary.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Parameters and source frames of the four-wall chart

All indices in the Lean code are zero based. In the manuscript, the central columns
are 1, 2 and the four successive leaves are 34, 56, 78 and 9(10).
-/

noncomputable section

namespace Boundary

/-- Strict positivity of the twelve parameters. The cross products are the
division-free version of strict decrease of the positive ratios `b i / a i`. -/
structure StrictCore (a b x : Fin 4 → ℝ) : Prop where
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  hx : ∀ i, 0 < x i
  hcross : ∀ i j, i < j → 0 < b i * a j - a i * b j

/-- Central columns followed by the four pivot columns, before doubling the leaves. -/
def core (a b : Fin 4 → ℝ) : Mat 4 6 ℝ :=
  !![ a 0,  b 0, 1, 0, 0, 0;
     -a 1, -b 1, 0, 1, 0, 0;
      a 2,  b 2, 0, 0, 1, 0;
     -a 3, -b 3, 0, 0, 0, 1]

def slot : Fin 10 → Fin 6 := ![0, 1, 2, 2, 3, 3, 4, 4, 5, 5]

def leafWeight (x : Fin 4 → ℝ) : Fin 10 → ℝ :=
  ![1, 1, 1, x 0, 1, x 1, 1, x 2, 1, x 3]

/-- The matrix in the four-wall family with all openings closed. -/
def sparse (a b x : Fin 4 → ℝ) : Source :=
  Matrix.of fun i j => core a b i (slot j) * leafWeight x j

/-- Add `r` times column `s` to column `d`. -/
def addColumn {k n : ℕ} (C : Mat k n ℝ) (s d : Fin n) (r : ℝ) : Mat k n ℝ :=
  C.updateCol d ((fun i => C i d) + r • (fun i => C i s))

/-- The operations are applied in the order 4 → 5, 5 → 4, 8 → 9, 9 → 8
in the manuscript's one-based numbering. -/
def openSource (a b x t : Fin 4 → ℝ) : Source :=
  addColumn (addColumn (addColumn (addColumn (sparse a b x)
    3 4 (t 0)) 4 3 (t 1)) 7 8 (t 2)) 8 7 (t 3)

def denomCols : Fin 4 → Fin 10 := ![0, 1, 6, 8]

def witnessCols : Fin 4 → Fin 4 → Fin 10 :=
  ![![4, 5, 6, 8], ![2, 3, 6, 8], ![2, 4, 8, 9], ![2, 4, 6, 7]]

end Boundary
