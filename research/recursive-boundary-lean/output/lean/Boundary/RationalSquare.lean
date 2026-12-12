import Boundary.RealLocalRing
import Boundary.Rational

/-!
# Clearing a square identity without losing the exceptional fibers

The relation is assumed only off the zero set of a rational gate. Its
numerator is a further multiplier, invertible at the selected point. The
coordinate used as final denominator only has to be nonzero somewhere on
the generating patch.
-/

noncomputable section

namespace Boundary.Normal

open Boundary.Affine MvPolynomial Set

variable {ι : Type} {P : Variety ι} {T : Set (Point ι)} {p : Point ι}
  {G F D : Point ι → ℝ}

theorem not_normal_of_fractions (hP : P.asIdeal = equations T) (hp : p ∈ realLocus P)
    {i : ι} (hx : ∃ x ∈ T, x i ≠ 0) (hg : RatOn univ G) (hgp : G p ≠ 0)
    (hf : RatOn {x | G x ≠ 0} F) (hD : RatOn {x | G x ≠ 0} D)
    (hs : ∀ x ∈ T, G x ≠ 0 → F x ^ 2 = D x * (x i) ^ 2) (hn : D p < 0) :
    ¬ IsIntegrallyClosed (LocalRingAt hp) := by
  obtain ⟨r,s,hrs⟩ := hg
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,e,hce⟩ := hD
  obtain ⟨x,hx,hxi⟩ := hx
  have hxP : x ∈ realLocus P := (subset_realLocus_iff.mpr hP.le) hx
  have hd : realPoly P (X i * b) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (realPoly_ne hxP (by rwa [eval_X])) (realPoly_ne hp (hab p hgp).1)
  have hr : realPoly P r ≠ 0 := by
    apply realPoly_ne hp
    intro hr
    exact hgp (by rw [(hrs p trivial).2,hr,zero_div])
  have hn' : eval p (c * e) < 0 := by
    obtain ⟨he,ht⟩ := hce p hgp
    rw [map_mul, ← (eq_div_iff he).mp ht, mul_assoc, ← pow_two]
    exact mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero he)
  let A := a * e
  let d := X i * b
  let E := c * e
  have h0 : realPoly P (r * (A ^ 2 - E * d ^ 2)) = 0 := by
    apply realPoly_zero hP
    intro y hy
    rw [map_mul]
    by_cases hyG : G y = 0
    · obtain ⟨hs',he'⟩ := hrs y trivial
      rw [← (eq_div_iff hs').mp he', hyG, zero_mul, zero_mul]
    obtain ⟨hb,hf'⟩ := hab y hyG
    obtain ⟨he,hD'⟩ := hce y hyG
    apply mul_eq_zero_of_right
    simp only [A,d,E,map_sub,map_mul,map_pow,eval_X,← (eq_div_iff hb).mp hf',
      ← (eq_div_iff he).mp hD']
    linear_combination (eval y b) ^ 2 * (eval y e) ^ 2 * (hs y hy hyG)
  rw [map_mul, map_sub, map_pow, map_mul (realPoly P) E (d ^ 2), map_pow] at h0
  exact not_normal_real_square hP hp hd
    (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hr)) hn'

end Boundary.Normal
