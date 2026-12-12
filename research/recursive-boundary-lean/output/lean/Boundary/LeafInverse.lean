import Boundary.Leaf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A rational section for the projected leaf frames

For the first two pairs, collinearity after subtracting the contribution
of the fourth leaf amounts to two *linear* equations in its weight.
After solving them, the last pair determines the third ratio and opening.
-/

noncomputable section

namespace Boundary.Reach

/-- The minor convention agrees with the determinant of the two columns. -/
theorem minor_det (u v : Vec) :
    minor u v = (Matrix.of ![u, v]).det := by
  rw [Matrix.det_fin_two]
  rfl

/-- Cramer's rule for the two linear functionals `minor r` and `minor s`. -/
def solve (r s : Vec) (b c : ℝ) : Vec :=
  fun j => (b * s j - c * r j) / minor r s

theorem solve_spec {r s : Vec} (h : minor r s ≠ 0) (b c : ℝ) :
    minor r (solve r s b c) = b ∧ minor s (solve r s b c) = c := by
  simp only [solve, minor] at h ⊢
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff h] <;> ring

def coeff (u v : Vec) (a b : ℝ) : Vec := b • u - a • v

theorem subtract_minor (u v z : Vec) (a b : ℝ) :
    minor (u - a • z) (v - b • z) =
      minor u v - minor (coeff u v a b) z := by
  simp only [coeff, minor, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem parallel {u v : Vec} (hu : u 0 ≠ 0) (h : minor u v = 0) :
    v = (v 0 / u 0) • u := by
  apply funext
  rw [Fin.forall_fin_two]
  constructor
  · exact (div_mul_cancel₀ _ hu).symm
  · change v 1 = v 0 / u 0 * u 1
    rw [div_mul_eq_mul_div, eq_div_iff hu, mul_comm (v 1), mul_comm (v 0)]
    exact sub_eq_zero.mp h

theorem pair_eq {u v z : Vec} {a b : ℝ} (hu : (u - a • z) 0 ≠ 0)
    (h : minor (coeff u v a b) z = minor u v) :
    v = ((v - b • z) 0 / (u - a • z) 0) • (u - a • z) + b • z := by
  apply sub_eq_iff_eq_add.mp
  apply parallel hu
  rw [subtract_minor, h, sub_self]

theorem basis_eq {u v : Vec} (h : minor u v ≠ 0) (z : Vec) :
    z = (minor z v / minor u v) • u + (minor u z / minor u v) • v := by
  apply funext
  rw [Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, minor] at h ⊢
  constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h] <;> ring

/-- The coefficient rows and right sides of the first two equations. -/
def row (i j : Fin 6) (p : Input) : Vec := coeff (p.2 i) (p.2 j) (p.1 i) (p.1 j)
def rhs (i j : Fin 6) (p : Input) : ℝ := minor (p.2 i) (p.2 j)
def pivot (p : Input) : ℝ := minor (row 0 1 p) (row 2 3 p)

/-- Recovered fourth weight and residual columns after its removal. -/
def last (p : Input) : Vec := solve (row 0 1 p) (row 2 3 p) (rhs 0 1 p) (rhs 2 3 p)
def res (i : Fin 6) (p : Input) : Vec := p.2 i - p.1 i • last p
def weights (p : Input) : Fin 4 → Vec := ![res 0 p, res 2 p, res 4 p, last p]
def gap (p : Input) : ℝ := minor (res 4 p) (last p)

def ratios (p : Input) : Fin 3 → ℝ :=
  ![res 1 p 0 / res 0 p 0, res 3 p 0 / res 2 p 0, minor (p.2 5) (last p) / gap p]

def opening (p : Input) : ℝ := minor (res 4 p) (p.2 5) / gap p - p.1 5

/-- Sufficient open conditions on the rational section. -/
structure Good (p : Input) : Prop where
  hpivot : 0 < pivot p
  hW : ∀ i j, i < j → 0 < minor (weights p i) (weights p j)
  hfirst : ∀ i, 0 < weights p i 0
  hx : ∀ i, 0 < ratios p i
  ht : 0 < opening p
  htail : 0 < minor (p.2 4) (p.2 5)

theorem decompose {p : Input} (h : Good p) :
    Decomposition p.1 p.2 (weights p) (ratios p) (opening p) := by
  have hlin := solve_spec (r := row 0 1 p) (s := row 2 3 p) h.hpivot.ne'
    (rhs 0 1 p) (rhs 2 3 p)
  refine ⟨h.hW, h.hfirst, h.hx, h.ht, h.htail, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sub_add_cancel (p.2 0) (p.1 0 • last p)).symm
  · exact pair_eq (u := p.2 0) (v := p.2 1) (z := last p) (a := p.1 0) (b := p.1 1)
      (h.hfirst 0).ne' hlin.1
  · exact (sub_add_cancel (p.2 2) (p.1 2 • last p)).symm
  · exact pair_eq (u := p.2 2) (v := p.2 3) (z := last p) (a := p.1 2) (b := p.1 3)
      (h.hfirst 1).ne' hlin.2
  · exact (sub_add_cancel (p.2 4) (p.1 4 • last p)).symm
  · have hg : gap p ≠ 0 := (h.hW 2 3 (by decide)).ne'
    change p.2 5 = (minor (p.2 5) (last p) / gap p) • res 4 p +
      (p.1 5 + (minor (res 4 p) (p.2 5) / gap p - p.1 5)) • last p
    rw [← add_sub_assoc, add_sub_cancel_left]
    exact basis_eq (u := res 4 p) (v := last p) hg _

theorem reachable_of_good {p : Input} (h : Good p) : Reachable p.1 p.2 :=
  ⟨_, _, _, decompose h⟩

end Boundary.Reach
