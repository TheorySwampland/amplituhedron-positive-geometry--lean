import Boundary.LocalSquare
import Boundary.Affine

/-!
# Conjugation and evaluation on a real algebraic patch

Use the actual complex coordinate ring. The ideal of a set of real points
is stable under coefficient conjugation. The residue at any real point of
its complex closure commutes with conjugation, even when the point does not
belong to the generating patch.
-/

noncomputable section

namespace Boundary.Normal

open Boundary.Affine MvPolynomial
open scoped Ideal.Quotient

attribute [local instance] RingHom.ker_isPrime

variable {ι : Type} {P : Variety ι} {T : Set (Point ι)} {p : Point ι}

abbrev CoordinateRing (P : Variety ι) := Poly ι ⧸ P.asIdeal

def atRealPoint (hp : p ∈ realLocus P) : CoordinateRing P →+* ℂ :=
  Ideal.Quotient.lift _ (eval (cx p)) (fun f hf => mem_realLocus.mp hp f hf)

theorem atRealPoint_mk (hp : p ∈ realLocus P) (f : Poly ι) :
    atRealPoint hp (Ideal.Quotient.mk P.asIdeal f) = eval (cx p) f := rfl

theorem maximal_atRealPoint (hp : p ∈ realLocus P) : (RingHom.ker (atRealPoint hp)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  exact fun z => ⟨Ideal.Quotient.mk _ (C z), by rw [atRealPoint_mk,eval_C]⟩

/-- The complex local ring at the maximal ideal of the real point. -/
abbrev LocalRingAt (hp : p ∈ realLocus P) := Localization.AtPrime (RingHom.ker (atRealPoint hp))

def coefficientConj : Poly ι →+* Poly ι := MvPolynomial.map (starRingEnd ℂ)

theorem eval_coefficientConj (f : Poly ι) (x : Point ι) :
    eval (cx x) (coefficientConj f) = starRingEnd ℂ (eval (cx x) f) := by
  have he : starRingEnd ℂ ∘ cx x = cx x := funext fun _ => Complex.conj_ofReal _
  rw [coefficientConj,eval_map,eval₂_comp,he]

theorem stable_conj (h : P.asIdeal = equations T) {f : Poly ι} (hf : f ∈ P.asIdeal) :
    coefficientConj f ∈ P.asIdeal := by
  rw [h, mem_equations] at hf ⊢
  intro x hx
  rw [eval_coefficientConj,hf x hx,map_zero]

def conjugation (h : P.asIdeal = equations T) : CoordinateRing P →+* CoordinateRing P :=
  Ideal.Quotient.lift P.asIdeal ((Ideal.Quotient.mk P.asIdeal).comp coefficientConj)
    (fun _ hf => Ideal.Quotient.eq_zero_iff_mem.mpr (stable_conj h hf))

theorem conjugation_mk (h : P.asIdeal = equations T) (f : Poly ι) :
    conjugation h (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (coefficientConj f) := rfl

theorem atRealPoint_conj (h : P.asIdeal = equations T) (hp : p ∈ realLocus P)
    (w : CoordinateRing P) : atRealPoint hp (conjugation h w) = starRingEnd ℂ (atRealPoint hp w) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [conjugation_mk,atRealPoint_mk,atRealPoint_mk,eval_coefficientConj]

def realPoly (P : Variety ι) : MvPolynomial ι ℝ →+* CoordinateRing P :=
  (Ideal.Quotient.mk P.asIdeal).comp (MvPolynomial.map Complex.ofRealHom)

theorem realPoly_fixed (h : P.asIdeal = equations T) (f : MvPolynomial ι ℝ) :
    conjugation h (realPoly P f) = realPoly P f := by
  have he : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom :=
    RingHom.ext fun x => Complex.conj_ofReal x
  rw [realPoly,RingHom.comp_apply,conjugation_mk,coefficientConj,map_map,he]

theorem atRealPoint_realPoly (hp : p ∈ realLocus P) (f : MvPolynomial ι ℝ) :
    atRealPoint hp (realPoly P f) = Complex.ofReal (eval p f) :=
  (MvPolynomial.map_eval Complex.ofRealHom p f).symm

theorem realPoly_ne (hp : p ∈ realLocus P) {f : MvPolynomial ι ℝ} (hn : eval p f ≠ 0) :
    realPoly P f ≠ 0 := by
  intro he
  have h := congrArg (atRealPoint hp) he
  rw [atRealPoint_realPoly,map_zero,Complex.ofReal_eq_zero] at h
  exact hn h

theorem realPoly_zero (h : P.asIdeal = equations T) {f : MvPolynomial ι ℝ}
    (hf : ∀ x ∈ T, eval x f = 0) : realPoly P f = 0 := by
  rw [realPoly,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,h,mem_equations]
  intro x hx
  rw [show eval (cx x) (MvPolynomial.map Complex.ofRealHom f) = Complex.ofReal (eval x f)
    from (MvPolynomial.map_eval Complex.ofRealHom x f).symm, hf x hx, Complex.ofReal_zero]

theorem not_normal_real_square (h : P.asIdeal = equations T) (hp : p ∈ realLocus P)
    {A d D : MvPolynomial ι ℝ} (hd : realPoly P d ≠ 0)
    (hs : realPoly P A ^ 2 = realPoly P D * realPoly P d ^ 2) (hn : eval p D < 0) :
    ¬ IsIntegrallyClosed (LocalRingAt hp) := by
  apply not_normal_local (atRealPoint hp) (conjugation h) (atRealPoint_conj h hp)
    hd (realPoly_fixed h A) (realPoly_fixed h d) hs
  rwa [atRealPoint_realPoly,Complex.ofReal_re]

end Boundary.Normal
