import Boundary.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The real common-transversal test

In the quotient chart the last two planes are graphs of two matrices acting
on columns. The discriminant used here has no denominators. When `B` is
invertible it is the characteristic discriminant of `B⁻¹ * A` multiplied by
`B.det ^ 2`. This makes the chart test polynomial even on the axes.
-/

noncomputable section

namespace Boundary.Transversal

open Matrix

abbrev Block := Mat 2 2 ℝ

/-- First coordinate of the image of the column `(p,q)`. -/
def fstImage (A : Block) (p q : ℝ) := A 0 0 * p + A 0 1 * q

/-- Second coordinate of the image of the column `(p,q)`. -/
def sndImage (A : Block) (p q : ℝ) := A 1 0 * p + A 1 1 * q

/-- The binary form `det(Au,Bu)`. -/
def pairForm (A B : Block) (p q : ℝ) :=
  fstImage A p q * sndImage B p q - sndImage A p q * fstImage B p q

/-- Polynomial discriminant of the binary form in the first block. -/
def disc (A B : Block) :=
  discrim (A 0 0 * B 1 0 - A 1 0 * B 0 0)
    (A 0 0 * B 1 1 + A 0 1 * B 1 0 - A 1 0 * B 0 1 - A 1 1 * B 0 0)
    (A 0 1 * B 1 1 - A 1 1 * B 0 1)

/-- The dual test handles a vector lying entirely in the second block. -/
theorem disc_transpose (A B : Block) : disc Aᵀ Bᵀ = disc A B := by
  simp only [disc, discrim, transpose_apply]
  ring

/-- An inverse-free relation to the usual matrix-pencil discriminant. -/
theorem disc_pencil (A B : Block) :
    disc A B =
      (A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1) ^ 2 -
        4 * A.det * B.det := by
  simp only [disc, discrim, det_fin_two]
  ring

/-- A homogeneous binary quadratic of strictly negative discriminant is anisotropic
over the reals. The chart at infinity is included. -/
theorem homogeneous_zero {a b c p q : ℝ} (hd : discrim a b c < 0)
    (h : a * (p * p) + b * p * q + c * (q * q) = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · have ha : a ≠ 0 := by
      intro he
      have hneg : b ^ 2 < 0 := by simpa [discrim, he] using hd
      exact (not_lt_of_ge (sq_nonneg b)) hneg
    simp [hq, ha] at h
    exact ⟨h, hq⟩
  · have hns : ∀ s : ℝ, discrim a b c ≠ s ^ 2 := fun s =>
      ne_of_lt (lt_of_lt_of_le hd (sq_nonneg s))
    exfalso
    apply quadratic_ne_zero_of_discrim_ne_sq hns (p / q)
    field_simp
    linear_combination h

theorem pairForm_zero {A B : Block} {p q : ℝ}
    (hd : disc A B < 0) (h : pairForm A B p q = 0) : p = 0 ∧ q = 0 := by
  apply homogeneous_zero hd
  unfold pairForm fstImage sndImage at h
  linear_combination h

/-- Dependence of both image vectors on the same nonzero vector would force
the binary form to vanish. -/
theorem second_zero {A B : Block} {p q r s : ℝ}
    (h : pairForm A B p q ≠ 0)
    (hA : fstImage A p q * s - sndImage A p q * r = 0)
    (hB : fstImage B p q * s - sndImage B p q * r = 0) : r = 0 ∧ s = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show pairForm A B p q * r = 0 by
      unfold pairForm
      linear_combination fstImage B p q * hA - fstImage A p q * hB)).resolve_left h
  · apply (mul_eq_zero.mp (show pairForm A B p q * s = 0 by
      unfold pairForm
      linear_combination sndImage B p q * hA - sndImage A p q * hB)).resolve_left h

/-- Every continuous family of graph matrices has an open negative locus. -/
theorem isOpen_negative {X : Type*} [TopologicalSpace X] {A B : X → Block}
    (hA : Continuous A) (hB : Continuous B) :
    IsOpen {x | disc (A x) (B x) < 0} := by
  apply isOpen_lt _ continuous_const
  unfold disc discrim
  fun_prop

/-- The two quotient graphs in the independent certificate, with column convention. -/
def graphThree : Block := !![37 / 72, -13 / 72; -11 / 72, 35 / 72]

def graphFour : Block := !![67 / 171, -24 / 171; -12 / 171, 63 / 171]

/-- The quotient-coordinate arithmetic only. The identification of this graph
chart with the source matrix is a separate geometric step. -/
theorem graph_certificate :
    graphThree.det ≠ 0 ∧ graphFour.det ≠ 0 ∧
      disc graphThree graphFour / graphFour.det ^ 2 = -152 / 42849 ∧
      disc graphThree graphFour < 0 := by
  norm_num [graphThree, graphFour, disc, discrim, det_fin_two]

theorem graph_neighborhood : ∃ U : Set (Block × Block), IsOpen U ∧
    (graphThree, graphFour) ∈ U ∧ ∀ z ∈ U, disc z.1 z.2 < 0 :=
  ⟨_, isOpen_negative continuous_fst continuous_snd, graph_certificate.2.2.2, fun _ hz => hz⟩

end Boundary.Transversal
