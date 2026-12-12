import Projection.Universal.Slope
import Boundary.ClosedLeaf
import Boundary.Transversal

/-!
# One family of two-frames for both sides of the fourth wall

Write a = u+v and let b be the common slope on a pair. In the
ordered basis [a,v] of that pair the block is
[[c+b(1-b), -b], [b-1, 1]]. Its determinant is c. Only the last
block varies, with c = 1+t. Differences of blocks have determinant
equal to a squared slope difference independently of t.
-/

noncomputable section

namespace Boundary.Universal

open Reach Transversal Matrix

def part (D : Columns) (i : Fin 3) : Block := Matrix.of ![D (lo i), D (hi i)]
def leaves (u v : Leaf) (i : Fin 3) : Block := !![u (lo i),v (lo i);u (hi i),v (hi i)]
def base (u v : Leaf) (i : Fin 3) := leaves (u+v) v i
def factor (b c : ℝ) : Block := !![c + b * (1-b),-b;b-1,1]
def height (t : ℝ) : Fin 3 → ℝ := ![1,1,1+t]
def leg (a v b c : ℝ) : Vec := ![a*c + (a*b-v)*(1-b),-(a*b-v)]
def ray (b c s : ℝ) : Vec := ![(1+s*b)*(1-b)+s*c,-(1+s*b)]

theorem factor_det (b c : ℝ) : (factor b c).det = c := by
  simp [factor,det_fin_two];ring

theorem difference_det (x y c d : ℝ) : (factor x c - factor y d).det = (x-y)^2 := by
  simp [factor,det_fin_two];ring

variable (u v : Leaf) (t : ℝ)

def arm (i : Fin 3) (j : Fin 6) : Vec :=
  leg ((u+v) j) (v j) (slope u v i) (height t i)

def family : Columns :=
  ![arm u v t 0 0,arm u v t 0 1,arm u v t 1 2,arm u v t 1 3,arm u v t 2 4,arm u v t 2 5]

theorem family_low (i : Fin 3) : family u v t (lo i) = arm u v t i (lo i) := by
  fin_cases i <;> rfl

theorem family_high (i : Fin 3) : family u v t (hi i) = arm u v t i (hi i) := by
  fin_cases i <;> rfl

theorem continuous_family : Continuous (family u v) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact continuous_const | exact (continuous_const.mul (continuous_const.add continuous_id)).add continuous_const

theorem part_family (i : Fin 3) :
    part (family u v t) i = base u v i * factor (slope u v i) (height t i) := by
  rw [part,family_low,family_high]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [arm,leg,base,leaves,factor,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem base_det (i : Fin 3) : (base u v i).det = area u v i := by
  rw [base,leaves,det_fin_two]
  rfl

theorem family_minor (i : Fin 3) :
    minor (family u v t (lo i)) (family u v t (hi i)) = area u v i * height t i := by
  rw [minor_det]
  change (part (family u v t) i).det = _
  rw [part_family,det_mul,base_det,factor_det]

theorem cross_leg (a b p q x c s : ℝ) :
    coeff (leg a p x c) (leg b q x c) (a+s*p) (b+s*q) =
      (a*q-p*b) • ray x c s := by
  funext i
  fin_cases i <;> simp [leg,coeff,ray] <;> ring

theorem family_row (i : Fin 3) (s : ℝ) :
    row (lo i) (hi i) ((u+v)+s • v,family u v t) =
      area u v i • ray (slope u v i) (height t i) s := by
  simp only [Reach.row,family_low,family_high,arm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,area]
  exact cross_leg _ _ _ _ _ _ _

theorem family_row_zero (i : Fin 3) :
    row (lo i) (hi i) (u+v,family u v t) =
      area u v i • ![1-slope u v i,-1] := by
  simpa only [zero_smul,add_zero,ray,zero_mul,one_mul] using family_row u v t i 0

theorem minor_smul (l r : ℝ) (x y : Vec) : minor (l • x) (r • y) = l*r*minor x y := by
  simp [minor];ring

theorem direction_minor (x y : ℝ) : minor ![1-x,-1] ![1-y,-1] = x-y := by
  simp [minor]

theorem tail : minor (family u v t 4) (family u v t 5) = area u v 2 * (1+t) :=
  family_minor u v t 2

end Boundary.Universal
