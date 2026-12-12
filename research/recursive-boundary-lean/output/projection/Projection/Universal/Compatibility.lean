import Projection.Universal.Weight

/-!
# The closed-wall equation at the simple and double roots

Writing the fourth leaf ratio as 1+s, the compatibility polynomial
is a negative multiple of
   (A-C)(B-C) s² + t(1+sA)(1+sB).
At t = 0 its double root is 1 in the original coordinate.
At negative t the value at 1 becomes strictly positive.
-/

noncomputable section

namespace Boundary.Universal

open Reach Reach.Closed Filter Topology

variable (u v : Leaf)

def test (t : ℝ) : ClosedInput := ((u,v),family u v t)

def gain := area u v 0 * area u v 1 * area u v 2 * (slope u v 0 - slope u v 1)

def gapProduct := (slope u v 0 - slope u v 2) * (slope u v 1 - slope u v 2)

theorem ray_formula (A B C d e f t s : ℝ) :
    d * 1 * minor (f • ray C (1+t) s) (e • ray B 1 s) -
    e * 1 * minor (f • ray C (1+t) s) (d • ray A 1 s) -
    f * (1+t) * minor (d • ray A 1 s) (e • ray B 1 s) =
      -(d*e*f*(A-B)) * ((A-C)*(B-C)*s^2 + t*(1+s*A)*(1+s*B)) := by
  simp only [minor_smul]
  simp [minor,ray]
  ring

theorem compatibility (t s : ℝ) :
    quad (test u v t) * ((1+s)*(1+s)) + lin (test u v t) * (1+s) + constTerm (test u v t) =
      -gain u v * (gapProduct u v*s^2 + t*(1+s*slope u v 0)*(1+s*slope u v 1)) := by
  rw [← mix_quad]
  have he : u + (1+s) • v = (u+v)+s • v := by rw [add_smul,one_smul,add_assoc]
  simp only [test,he,mix]
  let a := (u+v)+s • v
  let P := (a, family u v t)
  let m := fun i => minor (family u v t (lo i)) (family u v t (hi i))
  let r := fun i => Reach.row (lo i) (hi i) P
  change m 0 * minor (r 2) (r 1) - m 1 * minor (r 2) (r 0) - m 2 * minor (r 0) (r 1) = _
  dsimp only [m,r,P,a]
  simp only [family_minor,family_row]
  exact ray_formula _ _ _ _ _ _ _ _

theorem value_one (t : ℝ) :
    quad (test u v t) + lin (test u v t) + constTerm (test u v t) = -gain u v*t := by
  simpa using compatibility u v t 0

theorem const_zero : constTerm (test u v 0) = -gain u v * gapProduct u v := by
  simpa using compatibility u v 0 (-1)

theorem linear_zero : lin (test u v 0) = -2 * quad (test u v 0) := by
  have h := compatibility u v 0 1
  rw [zero_mul,zero_mul,add_zero,one_pow,mul_one,← const_zero] at h
  linarith

theorem quad_zero : quad (test u v 0) = -gain u v * gapProduct u v := by
  linarith [linear_zero u v,value_one u v 0,const_zero u v]

theorem disc_zero : disc (test u v 0) = 0 := by
  rw [disc,discrim,linear_zero,quad_zero,const_zero]
  ring

variable {u v} (h : Ordered u v)
include h

theorem gain_pos : 0 < gain u v :=
  mul_pos (mul_pos (mul_pos (area_pos h 0) (area_pos h 1)) (area_pos h 2))
    (sub_pos.mpr (slope01 h))

theorem quad_neg : quad (test u v 0) < 0 := by
  rw [quad_zero]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (gain_pos h))
    (mul_pos (sub_pos.mpr (slope02 h)) (sub_pos.mpr (slope12 h)))

theorem root_zero : root (test u v 0) = 1 := by
  rw [root,linear_zero,disc_zero,Real.sqrt_zero,sub_zero,neg_mul,neg_neg,
    div_self (mul_ne_zero (by norm_num) (quad_neg h).ne)]

theorem lift_zero : liftInput (test u v 0) = start u v := by
  rw [liftInput,root_zero h,one_smul]
  rfl

theorem disc_pos {t : ℝ} (ht : t < 0) (hq : quad (test u v t) < 0) :
    0 < disc (test u v t) := by
  have hv : 0 < quad (test u v t) + lin (test u v t) + constTerm (test u v t) := by
    rw [value_one]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (gain_pos h)) ht
  unfold disc discrim
  nlinarith [mul_neg_of_neg_of_pos hq hv,sq_nonneg (2*quad (test u v t) + lin (test u v t))]


theorem closed_image :
    ∃ D : Columns, 0 < minor (D 4) (D 5) ∧
      ∀ᶠ g in 𝓝 (graphOf D), ClosedReachable u v (frameOf D g) := by
  have hc : Continuous (test u v) := continuous_const.prodMk (continuous_family u v)
  have hq := quad_neg h
  have hr : 0 < root (test u v 0) := by rw [root_zero h]; exact one_pos
  have hl : Ready (liftInput (test u v 0)) := by rw [lift_zero h]; exact ready h
  have he : ∀ᶠ p in 𝓝 (test u v 0), quad p < 0 ∧ 0 < root p ∧ Ready (liftInput p) :=
    (cont_quad.eventually (Iio_mem_nhds hq)).and
      (((cont_root hq.ne).eventually (Ioi_mem_nhds hr)).and
        ((cont_lift hq.ne).eventually (eventually_ready hl)))
  have hs := ((hc.tendsto 0).eventually he).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ)))
  obtain ⟨t,⟨hn,hp,hg⟩,ht⟩ := (hs.and (show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from
    self_mem_nhdsWithin)).exists
  have hd : 0 < minor (family u v t 4) (family u v t 5) := hg.htail
  refine ⟨family u v t,hd,?_⟩
  have ht' := ((continuous_const (y := (u,v))).prodMk (continuous_frameOf (family u v t))).tendsto
    (graphOf (family u v t))
  rw [frameOf_graphOf hd.ne'] at ht'
  exact ht'.eventually (eventually_closed_of_ready hn.ne (disc_pos h ht hn) hp hg)

end Boundary.Universal
