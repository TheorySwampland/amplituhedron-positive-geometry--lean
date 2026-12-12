import Projection.Universal.Sign
import Mathlib.Tactic.Positivity

/-!
# Three ordered slopes and positive leaf coefficients

For a pair with entries of opposite signs, interpolate the two
ratios v/(u+v) with weights |u+v|. The resulting slope lies strictly
between the consecutive ratios. Each pair has a common positive offset.
-/

noncomputable section

namespace Boundary.Universal

open Reach

attribute [local irreducible] Positive Matrix.det normalized
set_option maxRecDepth 4096

def lo : Fin 3 → Fin 6 := ![0,2,4]
def hi : Fin 3 → Fin 6 := ![1,3,5]

structure Ordered (u v : Leaf) : Prop where
  low : ∀ i, u (lo i) < 0 ∧ v (lo i) < 0
  high : ∀ i, 0 < u (hi i) ∧ 0 < v (hi i)
  near : ∀ i : Fin 5, 0 < u i.castSucc * v i.succ - v i.castSucc * u i.succ

theorem ordered {Z : Data} (hp : Positive Z) : Ordered (leafNine Z) (leafTen Z) := by
  have hm := normalized_positive (n := 8) hp
  have he := headBlock_normalized (n := 8) hp
  constructor
  · intro i
    have h := signs hm he (lo i).succ.succ
    change 0 < (-1 : ℝ) ^ (lo i).succ.succ.val * -leafNine Z (lo i) ∧
      0 < (-1 : ℝ) ^ (lo i).succ.succ.val * -leafTen Z (lo i) at h
    have hs : (-1 : ℝ) ^ (lo i).succ.succ.val = 1 := by fin_cases i <;> norm_num [lo]
    rw [hs] at h
    simpa using h
  · intro i
    have h := signs hm he (hi i).succ.succ
    change 0 < (-1 : ℝ) ^ (hi i).succ.succ.val * -leafNine Z (hi i) ∧
      0 < (-1 : ℝ) ^ (hi i).succ.succ.val * -leafTen Z (hi i) at h
    have hs : (-1 : ℝ) ^ (hi i).succ.succ.val = -1 := by fin_cases i <;> norm_num [hi]
    rw [hs] at h
    simpa using h
  · intro i
    exact adjacent hm he i.succ.succ

variable (u v : Leaf)

def span (i : Fin 3) := (u+v) (hi i) - (u+v) (lo i)
def slope (i : Fin 3) := (v (hi i) - v (lo i)) / span u v i
def offset (i : Fin 3) := (u+v) (lo i) * slope u v i - v (lo i)
def area (i : Fin 3) := (u+v) (lo i) * v (hi i) - v (lo i) * (u+v) (hi i)

variable {u v} (h : Ordered u v)

include h

theorem span_pos (i : Fin 3) : 0 < span u v i :=
  sub_pos.mpr ((add_neg (h.low i).1 (h.low i).2).trans (add_pos (h.high i).1 (h.high i).2))

theorem area_pos (i : Fin 3) : 0 < area u v i := by
  have hp : 0 < u (lo i) * v (hi i) - v (lo i) * u (hi i) := by
    fin_cases i
    · exact h.near 0
    · exact h.near 2
    · exact h.near 4
  unfold area
  simp only [Pi.add_apply]
  linarith

theorem slope_pos (i : Fin 3) : 0 < slope u v i :=
  div_pos (sub_pos.mpr ((h.low i).2.trans (h.high i).2)) (span_pos h i)

theorem slope_lt (i : Fin 3) : slope u v i < 1 := by
  apply (div_lt_one (span_pos h i)).mpr
  simp only [span,Pi.add_apply]
  linarith [(h.high i).1,(h.low i).1]

theorem slope_mul (i : Fin 3) :
    slope u v i * ((u+v) (hi i) - (u+v) (lo i)) = v (hi i) - v (lo i) :=
  div_mul_cancel₀ _ (span_pos h i).ne'

theorem high_offset (i : Fin 3) :
    (u+v) (hi i) * slope u v i - v (hi i) = offset u v i := by
  unfold offset
  linear_combination slope_mul h i

theorem offset_pos (i : Fin 3) : 0 < offset u v i := by
  have he : offset u v i * span u v i = area u v i := by
    unfold offset span area
    linear_combination (u+v) (lo i) * slope_mul h i
  exact pos_of_mul_pos_left (he.symm ▸ area_pos h i) (span_pos h i).le

theorem slope_bounds (i : Fin 3) :
    v (hi i) / (u+v) (hi i) < slope u v i ∧ slope u v i < v (lo i) / (u+v) (lo i) := by
  constructor
  · apply (div_lt_iff₀' (add_pos (h.high i).1 (h.high i).2)).mpr
    exact sub_pos.mp ((high_offset h i).symm ▸ offset_pos h i)
  · apply (lt_div_iff_of_neg' (add_neg (h.low i).1 (h.low i).2)).mpr
    exact sub_pos.mp (offset_pos h i)

theorem decrease {i j : Fin 3} (he : i.val + 1 = j.val) :
    slope u v j < slope u v i := by
  have ha : 0 < u (hi i) * v (lo j) - v (hi i) * u (lo j) := by
    fin_cases i <;> fin_cases j <;> first | contradiction | exact h.near 1 | exact h.near 3
  refine (slope_bounds h j).2.trans (lt_trans ?_ (slope_bounds h i).1)
  rw [lt_div_iff₀ (show 0 < (u+v) (hi i) from add_pos (h.high i).1 (h.high i).2),
    div_mul_eq_mul_div,div_lt_iff_of_neg (show (u+v) (lo j) < 0 from add_neg (h.low j).1 (h.low j).2)]
  simp only [Pi.add_apply]
  linarith

theorem slope01 : slope u v 1 < slope u v 0 := decrease h rfl
theorem slope12 : slope u v 2 < slope u v 1 := decrease h rfl
theorem slope02 : slope u v 2 < slope u v 0 := (slope12 h).trans (slope01 h)

end Boundary.Universal
