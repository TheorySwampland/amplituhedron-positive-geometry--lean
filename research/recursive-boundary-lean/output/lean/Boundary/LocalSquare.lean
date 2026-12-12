import Boundary.NegativeSquare
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# A real point where an integral square root cannot be regular

The coefficient ring is a complex affine coordinate domain. The evaluation
map is at a real point and its kernel determines the localization. The
denominator of the prospective square root can vanish at this point.
-/

noncomputable section

namespace Boundary.Normal

attribute [local instance] RingHom.ker_isPrime

variable {R : Type*} [CommRing R] [IsDomain R]

theorem not_normal_local (ev : R →+* ℂ) (σ : R →+* R)
    (hσ : ∀ w, ev (σ w) = starRingEnd ℂ (ev w))
    {A d D : R} (hd : d ≠ 0) (hA : σ A = A) (hd' : σ d = d)
    (hs : A ^ 2 = D * d ^ 2) (hneg : (ev D).re < 0) :
    ¬ IsIntegrallyClosed (Localization.AtPrime (RingHom.ker ev)) := by
  let M := (RingHom.ker ev).primeCompl
  let L := Localization.AtPrime (RingHom.ker ev)
  let j := algebraMap R L
  have hi : Function.Injective j := FaithfulSMul.algebraMap_injective R L
  have hm : M ≤ M.comap σ := by
    intro x hx
    change ev (σ x) ≠ 0
    rw [hσ]
    exact star_ne_zero.mpr (show ev x ≠ 0 from hx)
  have hv (w : M) : IsUnit (ev w) :=
    isUnit_iff_ne_zero.mpr (show ev w ≠ 0 from w.property)
  let e : L →+* ℂ := IsLocalization.lift (M := M) (g := ev) hv
  let t : L →+* L := IsLocalization.map (M := M) (T := M) L σ hm
  have he (x : R) : e (j x) = ev x := IsLocalization.lift_eq hv x
  have ht (x : R) : t (j x) = j (σ x) := IsLocalization.map_eq (Q := L) (S := L) (g := σ) hm x
  have hc : e.comp t = (starRingEnd ℂ).comp e := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    change e (t (j x)) = starRingEnd ℂ (e (j x))
    rw [ht,he,he,hσ]
  have hconj (w : L) : (e (t w)).im = -(e w).im := by
    have hw : e (t w) = starRingEnd ℂ (e w) := DFunLike.congr_fun hc w
    rw [hw]
    exact Complex.conj_im _
  apply not_normal_of_negative_square e t hconj (A := j A) (d := j d) (D := j D)
  · exact fun h => hd (hi (h.trans (map_zero j).symm))
  · rw [ht,hA]
  · rw [ht,hd']
  · rw [← map_pow,hs,map_mul,map_pow]
  · rwa [he]

end Boundary.Normal
