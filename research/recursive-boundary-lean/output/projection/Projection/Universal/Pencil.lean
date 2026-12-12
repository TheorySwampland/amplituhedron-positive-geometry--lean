import Projection.Universal.Opening
import Projection.Universal.Determinant

/-!
# An explicit negative discriminant for every ordered configuration

If the three slopes are x > y > z, then up to a positive square
the pencil discriminant equals
t (x-y)² [ t (x-y)² - 4 (x-z)(y-z) ].
Thus every sufficiently small positive opening has the required
strict inequality. The same t gives an open image via the rational
section.
-/

noncomputable section

namespace Boundary.Universal

open Reach Transversal Matrix Filter Topology

attribute [local irreducible] Matrix.det Matrix.inv

theorem disc_difference (P Q : Block) :
    disc P Q = (P.det+Q.det-(P-Q).det)^2 - 4*P.det*Q.det := by
  rw [disc_pencil]
  simp only [det_fin_two,Matrix.sub_apply]
  ring

theorem scaled_discriminant (P Q : Block) (c d x y z t : ℝ)
    (hP : P.det*c = d*(x-z)^2) (hQ : Q.det*c = d*(y-z)^2)
    (hD : (P-Q).det*c = d*((1+t)*(x-y)^2)) :
    disc P Q * c^2 = d^2 * t * (x-y)^2 * (t*(x-y)^2 - 4*(x-z)*(y-z)) := by
  rw [disc_difference]
  calc
    _ = (P.det*c+Q.det*c-(P-Q).det*c)^2 - 4*(P.det*c)*(Q.det*c) := by ring
    _ = _ := by rw [hP,hQ,hD];ring

variable {u v : Leaf} {t : ℝ} (h : Ordered u v)

def limit (u v : Leaf) :=
  4 * (slope u v 0 - slope u v 2) * (slope u v 1 - slope u v 2) /
    (slope u v 0 - slope u v 1)^2

include h

theorem limit_pos : 0 < limit u v :=
  div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (slope02 h))) (sub_pos.mpr (slope12 h)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (slope01 h).ne'))

theorem disc_negative (ht : 0 < t) (hb : t < limit u v) :
    disc (third (E u v t)) (fourth (E u v t) u v) < 0 := by
  have hd : minor (family u v t 4) (family u v t 5) ≠ 0 := by
    rw [tail];exact (mul_pos (area_pos h _) (add_pos one_pos ht)).ne'
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr (slope01 h).ne')
  have hl := (lt_div_iff₀ hs).mp hb
  have he := scaled_discriminant _ _ _ _ _ _ _ _ (detA h hd) (detB h hd) (detAB h hd)
  have hneg : disc (A u v t) (B u v t) * (scale u v t)^2 < 0 := by
    rw [he]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (sq_pos_of_pos (area_pos h _)) ht) hs)
      (sub_neg.mpr hl)
  exact neg_of_mul_neg_left hneg (sq_nonneg _)

theorem valid (ht : 0 < t) (hb : t < limit u v) : Valid (E u v t) u v := by
  have hd : minor (family u v t 4) (family u v t 5) ≠ 0 := by
    rw [tail];exact (mul_pos (area_pos h _) (add_pos one_pos ht)).ne'
  refine ⟨?_,?_,disc_negative h ht hb⟩
  · rw [left_pivot,det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (E_ne h hd)
  · rw [left_image]
    exact G_ne h hd

theorem opened :
    ∃ D : Columns, 0 < minor (D 4) (D 5) ∧ Valid (normalize D) u v ∧
      ∀ᶠ g in 𝓝 (graphOf D), Reachable (u+v) (frameOf D g) := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), t < limit u v := Iio_mem_nhds (limit_pos h)
  have hs := (hh.and (small_good h)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,⟨hb,hg⟩,ht⟩ := (hs.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  exact ⟨family u v t,(hg ht).htail,valid h ht hb,open_image (hg ht)⟩

end Boundary.Universal
