import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# A separate local argument for the usual normality convention

Draft. Nothing in the real-interior proof imports this file.
The intended domain is the complex local ring of the fourth component at
the real reference point. The hypotheses explicitly retain the conjugation
action and its compatibility with evaluation. The denominator need only
be nonzero in the domain, and may vanish at the point.
-/

noncomputable section

namespace Boundary.Normal

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In a normal domain an integral fraction with this specific monic
relation can be written without the denominator. -/
theorem regular_of_square [IsIntegrallyClosed R] {A d D : R} (hd : d ≠ 0)
    (hs : A ^ 2 = D * d ^ 2) : ∃ w : R, w * d = A ∧ w ^ 2 = D := by
  let K := FractionRing R
  let j := algebraMap R K
  have hi : Function.Injective j := IsFractionRing.injective R K
  have hj : j d ≠ 0 := fun h => hd (hi (h.trans (map_zero j).symm))
  have hpow : (j A / j d) ^ 2 = j D := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hj), ← map_pow, hs, map_mul, map_pow]
  have hi' : IsIntegral R ((j A / j d) ^ 2) := by
    rw [hpow]
    exact isIntegral_algebraMap
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_pow (by decide : 0 < 2) hi')
  change j w = j A / j d at hw
  refine ⟨w, hi ?_, hi ?_⟩
  · rw [map_mul, hw, div_mul_cancel₀ _ hj]
  · rw [map_pow, hw, hpow]

theorem not_normal_of_negative_square (ev : R →+* ℂ) (σ : R →+* R)
    (hσ : ∀ w : R, (ev (σ w)).im = -(ev w).im)
    {A d D : R} (hd : d ≠ 0) (hA : σ A = A) (hd' : σ d = d)
    (hs : A ^ 2 = D * d ^ 2) (hneg : (ev D).re < 0) :
    ¬ IsIntegrallyClosed R := by
  intro hnormal
  letI := hnormal
  obtain ⟨w, hw, hw'⟩ := regular_of_square hd hs
  have hfix : σ w = w := by
    apply mul_right_cancel₀ hd
    calc
      σ w * d = σ (w * d) := by rw [map_mul, hd']
      _ = w * d := by rw [hw, hA]
  have him := hσ w
  rw [hfix] at him
  have hzero : (ev w).im = 0 := by linarith
  rw [← hw', map_pow, pow_two, Complex.mul_re, hzero, mul_zero, sub_zero] at hneg
  exact (mul_self_nonneg (ev w).re).not_gt hneg

/-- The line relation on the four-wall chart. No division by the coordinate
of the chosen upper row is needed before passing to the fraction field. -/
theorem not_normal_of_pencil (ev : R →+* ℂ) (σ : R →+* R)
    (hσ : ∀ w : R, (ev (σ w)).im = -(ev w).im)
    {a b c d e : R} (hd : d ≠ 0) (hb : σ b = b) (hc : σ c = c)
    (hd' : σ d = d) (he : σ e = e)
    (hrel : a * d ^ 2 + b * d * e + c * e ^ 2 = 0)
    (hneg : (ev (b ^ 2 - 4 * a * c)).re < 0) :
    ¬ IsIntegrallyClosed R := by
  refine not_normal_of_negative_square ev σ hσ (A := b * d + 2 * c * e)
    hd ?_ hd' ?_ hneg
  · simp only [map_add, map_mul, map_ofNat, hb, hc, hd', he]
  · linear_combination 4 * c * hrel

end Boundary.Normal

#check @Boundary.Normal.not_normal_of_pencil
#print axioms Boundary.Normal.not_normal_of_pencil
