import Boundary.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Two-row frames in the six-dimensional quotient

The first eight external rows are used as the ambient basis. In the quotient by
the first two, the fourth leaf at ratio one is the sum of the last two external
rows. `a` records this sum *before* the addition of column 9 into column 8.
The six entries of `D` are the columns of a two-row frame, in label order.
-/

noncomputable section

namespace Boundary.Reach

abbrev Vec := Fin 2 → ℝ
abbrev Leaf := Fin 6 → ℝ
abbrev Columns := Fin 6 → Vec
abbrev Input := Leaf × Columns

def minor (u v : Vec) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The fourth leaf is fixed at ratio one. The other three ratios are free. -/
structure Decomposition (a : Leaf) (D : Columns) (W : Fin 4 → Vec) (x : Fin 3 → ℝ)
    (t : ℝ) : Prop where
  hW : ∀ i j, i < j → 0 < minor (W i) (W j)
  hfirst : ∀ i, 0 < W i 0
  hx : ∀ i, 0 < x i
  ht : 0 < t
  htail : 0 < minor (D 4) (D 5)
  col0 : D 0 = W 0 + a 0 • W 3
  col1 : D 1 = x 0 • W 0 + a 1 • W 3
  col2 : D 2 = W 1 + a 2 • W 3
  col3 : D 3 = x 1 • W 1 + a 3 • W 3
  col4 : D 4 = W 2 + a 4 • W 3
  col5 : D 5 = x 2 • W 2 + (a 5 + t) • W 3

/-- Reachability by the displayed family of projected leaf frames. -/
def Reachable (a : Leaf) (D : Columns) : Prop :=
  ∃ W x t, Decomposition a D W x t

/-- The projected sum of the last two external rows at the reference matrix. -/
def a₀ : Leaf := ![-13, 11, -9, 7, -5, 3]

/-- The matrix `WV` with fourth opening `1/2`, written by columns. -/
def D₀ : Columns :=
  ![![-22, -189], ![26, 171], ![-16, -128], ![16, 112], ![-8, -64], ![9, 127 / 2]]

def p₀ : Input := (a₀, D₀)

end Boundary.Reach
