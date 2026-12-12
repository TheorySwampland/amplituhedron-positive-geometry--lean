import Projection.Universal.Block

/-!
# Two projected graph matrices without division

Keep all identities in the original (u,v) basis of the fourth
leaf. A common shear changes it to (u+v,v) when computing the
determinants. Normalization of the two-frame is used only via
multiplication back by its final two-row block.
-/

noncomputable section

namespace Boundary.Universal

open Reach Transversal Matrix

attribute [local irreducible] Matrix.det Matrix.inv

def shear : Block := !![1,0;1,1]

theorem shear_det : shear.det = 1 := by simp [shear,det_fin_two]

theorem leaves_shear (u v : Leaf) (i : Fin 3) :
    leaves u v i * shear = base u v i := by
  ext j l
  fin_cases j <;> fin_cases l <;>
    simp [shear,leaves,base,Matrix.mul_apply,Fin.sum_univ_two]

theorem part_normalize {D : Columns} (hd : minor (D 4) (D 5) ≠ 0) (i : Fin 3) :
    part (normalize D) i * part D 2 = part D i := by
  have he (j : Fin 6) (l : Fin 2) :
      normalize D j 0 * D 4 l + normalize D j 1 * D 5 l = D j l :=
    congrFun (basis_eq hd (D j)).symm l
  ext j l
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases j
  · exact he (lo i) l
  · exact he (hi i) l

def imagePair (u v : Leaf) (E : Columns) (i : Fin 3) : Block :=
  leaves u v i - part E i * leaves u v 2

theorem left_image (u v : Leaf) (E : Columns) :
    left (project E u) (project E v) = imagePair u v E 0 := by
  ext j l
  fin_cases j <;> fin_cases l <;>
    simp [left,project,imagePair,part,leaves,lo,hi,sub_add_eq_sub_sub] <;> rfl

theorem right_image (u v : Leaf) (E : Columns) :
    right (project E u) (project E v) = imagePair u v E 1 := by
  ext j l
  fin_cases j <;> fin_cases l <;>
    simp [right,project,imagePair,part,leaves,lo,hi,sub_add_eq_sub_sub] <;> rfl

theorem left_pivot (E : Columns) : left (project E e₄) (project E e₅) = -part E 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [left,project,part,lo,hi,e₄,e₅]

theorem third_product {E : Columns} (he : (part E 0).det ≠ 0) :
    third E * part E 0 = part E 1 := by
  have h₀ : early E = part E 0 := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have h₁ : late E = part E 1 := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  rw [third_formula,h₀,h₁]
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he),Matrix.mul_one]

theorem fourth_product {E : Columns} {u v : Leaf} (he : (imagePair u v E 0).det ≠ 0) :
    fourth E u v * imagePair u v E 0 = imagePair u v E 1 := by
  rw [← left_image,← right_image]
  exact graph_times_left (by rw [left_image]; exact he)

variable (u v : Leaf) (t : ℝ)

def F (i : Fin 3) := factor (slope u v i) (height t i)
def E := normalize (family u v t)
def G (i : Fin 3) := imagePair u v (E u v t) i

theorem pair_shear (i : Fin 3) :
    G u v t i * shear = base u v i - part (E u v t) i * base u v 2 := by
  rw [G,imagePair,Matrix.sub_mul,Matrix.mul_assoc,leaves_shear,leaves_shear]

theorem Fdet (i : Fin 3) : (F u v t i).det = height t i := factor_det _ _

theorem Fdiff (i j : Fin 3) :
    (F u v t i - F u v t j).det = (slope u v i - slope u v j)^2 :=
  difference_det _ _ _ _

variable {u v t} (hd : minor (family u v t 4) (family u v t 5) ≠ 0)

include hd

theorem part_product (i : Fin 3) :
    part (E u v t) i * (base u v 2 * F u v t 2) = base u v i * F u v t i := by
  have he := part_normalize hd i
  rw [part_family u v t 2,part_family u v t i] at he
  exact he

theorem pair_product (i : Fin 3) :
    G u v t i * shear * F u v t 2 = base u v i * (F u v t 2 - F u v t i) := by
  rw [pair_shear,Matrix.sub_mul,Matrix.mul_assoc,part_product hd,Matrix.mul_sub]

theorem Gdet (i : Fin 3) : (G u v t i).det * (1+t) =
    area u v i * (slope u v 2 - slope u v i)^2 := by
  have he := congrArg Matrix.det (pair_product hd i)
  rw [det_mul,det_mul,shear_det,mul_one,Fdet,det_mul,base_det,Fdiff] at he
  exact he

end Boundary.Universal
