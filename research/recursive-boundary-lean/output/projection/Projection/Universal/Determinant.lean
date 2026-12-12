import Projection.Universal.Elimination

/-!
# The three determinants controlling the pencil

After multiplication by the common factor det(G₀)(1+t) the three
determinants reduce to squared slope differences, with the extra
factor 1+t on the third. These are identities for the two actual
projected graph matrices used by the rank obstruction.
-/

noncomputable section

namespace Boundary.Universal

open Reach Transversal Matrix

attribute [local irreducible] Matrix.det Matrix.inv

variable {u v : Leaf} {t : ℝ} (h : Ordered u v)
    (hd : minor (family u v t 4) (family u v t 5) ≠ 0)

def A (u v : Leaf) (t : ℝ) := third (E u v t)
def B (u v : Leaf) (t : ℝ) := fourth (E u v t) u v
def scale (u v : Leaf) (t : ℝ) := (G u v t 0).det * (1+t)

include h hd

theorem E_ne : (part (E u v t) 0).det ≠ 0 := by
  have he := congrArg Matrix.det (part_product hd 0)
  rw [det_mul,det_mul,det_mul,base_det,base_det,Fdet,Fdet] at he
  have hv : (part (E u v t) 0).det * (area u v 2 * (1+t)) = area u v 0 * 1 := he
  exact (mul_ne_zero_iff.mp (hv.trans_ne (mul_ne_zero (area_pos h _).ne' one_ne_zero))).1

theorem scale_pos : 0 < scale u v t := by
  rw [scale,Gdet hd]
  exact mul_pos (area_pos h _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (slope02 h).ne))

theorem G_ne : (G u v t 0).det ≠ 0 := (mul_ne_zero_iff.mp (scale_pos h hd).ne').1

theorem A_image : A u v t * (base u v 0 * F u v t 0) = base u v 1 * F u v t 1 := by
  rw [← part_product hd 0,← Matrix.mul_assoc,A,third_product (E_ne h hd),part_product hd 1]

theorem B_image : B u v t * G u v t 0 = G u v t 1 :=
  fourth_product (G_ne h hd)

theorem difference_image :
    (A u v t - B u v t) * G u v t 0 * shear * F u v t 0 =
      base u v 1 * (F u v t 1 - F u v t 0) := by
  have he : (A u v t - B u v t) * G u v t 0 * shear =
      A u v t * base u v 0 - base u v 1 := by
    rw [Matrix.sub_mul,B_image h hd,Matrix.sub_mul,Matrix.mul_assoc,pair_shear,pair_shear,
      Matrix.mul_sub,← Matrix.mul_assoc,show A u v t * part (E u v t) 0 =
        part (E u v t) 1 from third_product (E_ne h hd)]
    abel
  rw [he,Matrix.sub_mul,Matrix.mul_assoc,A_image h hd,Matrix.mul_sub]

theorem detA : (A u v t).det * scale u v t =
    area u v 1 * (slope u v 0 - slope u v 2)^2 := by
  have he := congrArg Matrix.det (A_image h hd)
  rw [det_mul,det_mul,det_mul,base_det,base_det,Fdet,Fdet] at he
  have hv : (A u v t).det * (area u v 0 * 1) = area u v 1 * 1 := he
  rw [mul_one,mul_one] at hv
  rw [scale,Gdet hd,← mul_assoc,hv,sub_sq_comm]

theorem detB : (B u v t).det * scale u v t =
    area u v 1 * (slope u v 1 - slope u v 2)^2 := by
  rw [scale,← mul_assoc,← det_mul,B_image h hd,Gdet hd,sub_sq_comm]

theorem detAB : (A u v t - B u v t).det * scale u v t =
    area u v 1 * ((1+t) * (slope u v 0 - slope u v 1)^2) := by
  have he := congrArg Matrix.det (difference_image h hd)
  rw [det_mul,det_mul,det_mul,shear_det,mul_one,Fdet,det_mul,base_det,Fdiff] at he
  have hv : (A u v t - B u v t).det * (G u v t 0).det * 1 =
      area u v 1 * (slope u v 1 - slope u v 0)^2 := he
  rw [mul_one] at hv
  rw [scale,← mul_assoc,hv,sub_sq_comm]
  ring

end Boundary.Universal
