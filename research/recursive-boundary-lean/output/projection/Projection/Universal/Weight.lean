import Projection.Universal.Block

/-!
# The exact fourth weight and the unperturbed closed section

The first two pairs recover (1,0) independently of the opening.
At zero all three residual pairs are equal positive multiples of
(1-b,-1), in increasing projective order.
-/

noncomputable section

namespace Boundary.Universal

open Reach

variable {u v : Leaf} (h : Ordered u v) (t : ℝ)

def direction (u v : Leaf) (i : Fin 3) : Vec := offset u v i • ![1-slope u v i,-1]

def start (u v : Leaf) : Input := (u+v,family u v 0)

theorem first_row : row 0 1 (u+v,family u v t) = area u v 0 • ![1-slope u v 0,-1] :=
  family_row_zero u v t 0

theorem second_row : row 2 3 (u+v,family u v t) = area u v 1 • ![1-slope u v 1,-1] :=
  family_row_zero u v t 1

theorem first_rhs : rhs 0 1 (u+v,family u v t) = area u v 0 := by
  have he : rhs 0 1 (u+v,family u v t) = area u v 0 * 1 := family_minor u v t 0
  exact he.trans (mul_one _)

theorem second_rhs : rhs 2 3 (u+v,family u v t) = area u v 1 := by
  have he : rhs 2 3 (u+v,family u v t) = area u v 1 * 1 := family_minor u v t 1
  exact he.trans (mul_one _)

theorem pivot_eq : pivot (u+v,family u v t) =
    area u v 0 * area u v 1 * (slope u v 0 - slope u v 1) := by
  rw [pivot,first_row,second_row,minor_smul,direction_minor]

include h

theorem pivot_pos : 0 < pivot (u+v,family u v t) := by
  rw [pivot_eq]
  exact mul_pos (mul_pos (area_pos h _) (area_pos h _)) (sub_pos.mpr (slope01 h))

theorem last_eq : last (u+v,family u v t) = ![1,0] := by
  have hd := (pivot_pos h t).ne'
  rw [pivot_eq] at hd
  rw [last,first_rhs,second_rhs,first_row,second_row]
  funext i
  rw [solve,minor_smul,direction_minor,div_eq_iff hd]
  fin_cases i <;> simp <;> ring

theorem direction_pos (i : Fin 3) : 0 < direction u v i 0 :=
  mul_pos (offset_pos h i) (sub_pos.mpr (slope_lt h i))

theorem direction_minor_pos {i j : Fin 3} (hij : slope u v j < slope u v i) :
    0 < minor (direction u v i) (direction u v j) := by
  rw [direction,direction,minor_smul,direction_minor]
  exact mul_pos (mul_pos (offset_pos h i) (offset_pos h j)) (sub_pos.mpr hij)

omit h in
theorem direction_end (i : Fin 3) : minor (direction u v i) ![1,0] = offset u v i := by
  simp [minor,direction]

theorem res_low (i : Fin 3) : res (lo i) (start u v) = direction u v i := by
  have he : height 0 i = 1 := by fin_cases i <;> simp [height]
  simp only [start,res,last_eq h,family_low,arm,he,direction,offset,leg]
  funext j
  fin_cases j <;> simp

theorem res_high (i : Fin 3) : res (hi i) (start u v) = direction u v i := by
  have he : height 0 i = 1 := by fin_cases i <;> simp [height]
  simp only [start,res,last_eq h,family_high,arm,he,direction,leg,high_offset h]
  funext j
  fin_cases j <;> simp

theorem weights_start :
    weights (start u v) = ![direction u v 0,direction u v 1,direction u v 2,![1,0]] := by
  have h₀ : res 0 (start u v) = direction u v 0 := res_low h 0
  have h₁ : res 2 (start u v) = direction u v 1 := res_low h 1
  have h₂ : res 4 (start u v) = direction u v 2 := res_low h 2
  have h₃ : last (start u v) = ![1,0] := last_eq h 0
  rw [weights,h₀,h₁,h₂,h₃]

theorem slopes_start (i : Fin 3) : Closed.slopes (start u v) i = 1 := by
  have he : Closed.slopes (start u v) i =
      res (hi i) (start u v) 0 / res (lo i) (start u v) 0 := by fin_cases i <;> rfl
  rw [he,res_high h,res_low h,div_self (direction_pos h i).ne']

theorem ready : Closed.Ready (start u v) := by
  refine ⟨pivot_pos h 0,?_,?_,fun i => (slopes_start h i).symm ▸ one_pos,?_⟩
  · intro i j hij
    rw [weights_start h]
    have he (r : Fin 3) : 0 < minor (direction u v r) ![1,0] := by
      rw [direction_end];exact offset_pos h r
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact direction_minor_pos h (slope01 h)
    · exact direction_minor_pos h (slope02 h)
    · exact he 0
    · exact direction_minor_pos h (slope12 h)
    · exact he 1
    · exact he 2
  · intro i
    rw [weights_start h]
    fin_cases i
    · exact direction_pos h 0
    · exact direction_pos h 1
    · exact direction_pos h 2
    · exact one_pos
  · change 0 < minor (family u v 0 4) (family u v 0 5)
    rw [tail,add_zero,mul_one]
    exact area_pos h 2

end Boundary.Universal
