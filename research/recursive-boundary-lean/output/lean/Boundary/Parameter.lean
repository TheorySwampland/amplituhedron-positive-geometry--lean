import Boundary.Source
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent row coordinates for the four adjacent column operations

Use the columns with labels 3, 6, 7, 10 as the four pivots. Each row then
has four free entries, and exactly one of these detects its wall. All four
openings may have either sign. The two products of consecutive opening
parameters come from the order of the column operations.
-/

noncomputable section

namespace Boundary.Pivot

/-- In the first two rows the free leaf entries have labels 4, 5. In the
last two rows they have labels 8, 9. The free central entries have labels 1, 2. -/
def rowSource (u : Chart) : Source :=
  !![u 0 0, u 0 1, 1, u 0 2, u 0 3, 0, 0, 0, 0, 0;
     u 1 0, u 1 1, 0, u 1 2, u 1 3, 1, 0, 0, 0, 0;
     u 2 0, u 2 1, 0, 0, 0, 0, 1, u 2 2, u 2 3, 0;
     u 3 0, u 3 1, 0, 0, 0, 0, 0, u 3 2, u 3 3, 1]

def opening : Fin 4 → Fin 4 := ![3, 2, 3, 2]

def scale (x : Fin 4 → ℝ) : Chart := Matrix.diagonal ![1, x 1, 1, x 3]

def param (a b x t : Fin 4 → ℝ) : Chart :=
  !![a 0,        b 0,        x 0 * (1 + t 0 * t 1), x 0 * t 0;
     -a 1 / x 1, -b 1 / x 1, t 1 / x 1,              1 / x 1;
     a 2,        b 2,        x 2 * (1 + t 2 * t 3), x 2 * t 2;
     -a 3 / x 3, -b 3 / x 3, t 3 / x 3,              1 / x 3]

def getA (u : Chart) : Fin 4 → ℝ :=
  ![u 0 0, -u 1 0 / u 1 3, u 2 0, -u 3 0 / u 3 3]

def getB (u : Chart) : Fin 4 → ℝ :=
  ![u 0 1, -u 1 1 / u 1 3, u 2 1, -u 3 1 / u 3 3]

def getX (u : Chart) : Fin 4 → ℝ :=
  ![u 0 2 - u 0 3 * (u 1 2 / u 1 3), 1 / u 1 3,
    u 2 2 - u 2 3 * (u 3 2 / u 3 3), 1 / u 3 3]

def getT (u : Chart) : Fin 4 → ℝ :=
  ![u 0 3 / getX u 0, u 1 2 / u 1 3, u 2 3 / getX u 2, u 3 2 / u 3 3]

/-- Only the core is strict. No inequalities are imposed on the openings. -/
def strict : Set Chart := {u | StrictCore (getA u) (getB u) (getX u)}

variable {a b x t : Fin 4 → ℝ} {u : Chart}

theorem scale_det (x : Fin 4 → ℝ) : (scale x).det = x 1 * x 3 := by
  simp [scale, Matrix.det_diagonal, Fin.prod_univ_four]

theorem scale_det_pos (hx : ∀ i, 0 < x i) : 0 < (scale x).det := by
  rw [scale_det]
  exact mul_pos (hx 1) (hx 3)

theorem getA_param (a b : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (t : Fin 4 → ℝ) :
    getA (param a b x t) = a := by
  have h₁ := (hx 1).ne'
  have h₃ := (hx 3).ne'
  funext i
  fin_cases i <;> simp [getA, param] <;> field_simp

theorem getB_param (a b : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (t : Fin 4 → ℝ) :
    getB (param a b x t) = b := by
  have h₁ := (hx 1).ne'
  have h₃ := (hx 3).ne'
  funext i
  fin_cases i <;> simp [getB, param] <;> field_simp

theorem getX_param (a b : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (t : Fin 4 → ℝ) :
    getX (param a b x t) = x := by
  have h₁ := (hx 1).ne'
  have h₃ := (hx 3).ne'
  funext i
  fin_cases i <;> simp [getX, param] <;> field_simp <;> ring

theorem getT_param (a b : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (t : Fin 4 → ℝ) :
    getT (param a b x t) = t := by
  have h₀ := (hx 0).ne'
  have h₁ := (hx 1).ne'
  have h₂ := (hx 2).ne'
  have h₃ := (hx 3).ne'
  unfold getT
  rw [getX_param a b hx]
  funext i
  fin_cases i <;> simp [param] <;> field_simp

theorem param_mem_strict (h : StrictCore a b x) (t : Fin 4 → ℝ) : param a b x t ∈ strict := by
  change StrictCore _ _ _
  rw [getA_param a b h.hx, getB_param a b h.hx, getX_param a b h.hx]
  exact h

theorem getX_pos (hu : u ∈ strict) (i : Fin 4) : 0 < getX u i :=
  (show StrictCore (getA u) (getB u) (getX u) from hu).hx i

theorem pivot_one_pos (hu : u ∈ strict) : 0 < u 1 3 :=
  one_div_pos.mp (getX_pos hu 1)

theorem pivot_three_pos (hu : u ∈ strict) : 0 < u 3 3 :=
  one_div_pos.mp (getX_pos hu 3)

private theorem reconstruct (p r s : ℝ) (hp : 0 < p - r * s) :
    (p - r * s) * (1 + r / (p - r * s) * s) = p := by
  field_simp
  ring

private theorem recover_div (a b : ℝ) (hb : b ≠ 0) :
    a / b / (1 / b) = a := by
  rw [div_div_div_cancel_right₀ hb, div_one]

private theorem recover_neg (a b : ℝ) (hb : b ≠ 0) :
    -(-a / b) / (1 / b) = a := by
  rw [neg_div b a, neg_neg, recover_div a b hb]

theorem param_get (hu : u ∈ strict) :
    param (getA u) (getB u) (getX u) (getT u) = u := by
  have h₀ := getX_pos hu 0
  have h₁ := (pivot_one_pos hu).ne'
  have h₂ := getX_pos hu 2
  have h₃ := (pivot_three_pos hu).ne'
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact reconstruct (u 0 2) (u 0 3) (u 1 2 / u 1 3) h₀
  · exact mul_div_cancel₀ (u 0 3) h₀.ne'
  · exact recover_neg (u 1 0) (u 1 3) h₁
  · exact recover_neg (u 1 1) (u 1 3) h₁
  · exact recover_div (u 1 2) (u 1 3) h₁
  · exact one_div_one_div (a := u 1 3)
  · rfl
  · rfl
  · exact reconstruct (u 2 2) (u 2 3) (u 3 2 / u 3 3) h₂
  · exact mul_div_cancel₀ (u 2 3) h₂.ne'
  · exact recover_neg (u 3 0) (u 3 3) h₃
  · exact recover_neg (u 3 1) (u 3 3) h₃
  · exact recover_div (u 3 2) (u 3 3) h₃
  · exact one_div_one_div (a := u 3 3)

def divisor (u : Chart) : Fin 4 → ℝ := ![getX u 0, u 1 3, getX u 2, u 3 3]

theorem divisor_pos (hu : u ∈ strict) (i : Fin 4) : 0 < divisor u i := by
  fin_cases i
  · exact getX_pos hu 0
  · exact pivot_one_pos hu
  · exact getX_pos hu 2
  · exact pivot_three_pos hu

theorem getT_eq_div (u : Chart) (i : Fin 4) : getT u i = u i (opening i) / divisor u i := by
  fin_cases i <;> rfl

theorem getT_nonneg_iff (hu : u ∈ strict) (i : Fin 4) :
    0 ≤ getT u i ↔ 0 ≤ u i (opening i) := by
  rw [getT_eq_div, le_div_iff₀ (divisor_pos hu i), zero_mul]

theorem getT_pos_iff (hu : u ∈ strict) (i : Fin 4) :
    0 < getT u i ↔ 0 < u i (opening i) := by
  rw [getT_eq_div, lt_div_iff₀ (divisor_pos hu i), zero_mul]

theorem getT_eq_zero_iff (hu : u ∈ strict) (i : Fin 4) :
    getT u i = 0 ↔ u i (opening i) = 0 := by
  rw [getT_eq_div, div_eq_iff (divisor_pos hu i).ne', zero_mul]

theorem param_opening_nonneg_iff (h : StrictCore a b x) (t : Fin 4 → ℝ) (i : Fin 4) :
    0 ≤ param a b x t i (opening i) ↔ 0 ≤ t i := by
  rw [← getT_nonneg_iff (param_mem_strict h t) i, getT_param a b h.hx t]

theorem param_opening_pos_iff (h : StrictCore a b x) (t : Fin 4 → ℝ) (i : Fin 4) :
    0 < param a b x t i (opening i) ↔ 0 < t i := by
  rw [← getT_pos_iff (param_mem_strict h t) i, getT_param a b h.hx t]

theorem param_opening_zero_iff (h : StrictCore a b x) (t : Fin 4 → ℝ) (i : Fin 4) :
    param a b x t i (opening i) = 0 ↔ t i = 0 := by
  rw [← getT_eq_zero_iff (param_mem_strict h t) i, getT_param a b h.hx t]

/-- The simultaneous four-wall point of the independent certificate. -/
def corner : Chart := param 1 ![4, 3, 2, 1] 1 0

theorem corner_core : StrictCore 1 ![4, 3, 2, 1] 1 := by
  refine ⟨fun _ => zero_lt_one, ?_, fun _ => zero_lt_one, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num

theorem corner_mem_strict : corner ∈ strict :=
  param_mem_strict corner_core 0

theorem corner_zero (i : Fin 4) : corner i (opening i) = 0 :=
  (param_opening_zero_iff corner_core 0 i).mpr rfl

end Boundary.Pivot
