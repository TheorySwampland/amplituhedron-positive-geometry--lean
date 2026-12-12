import Boundary.HomogeneousPoint
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Real homogeneous equations for the projective frame image

In coordinates indexed by all ordered four-tuples, including repetitions,
one can avoid sorting signs. At a nonzero coordinate I the matrix of single
replacements reconstructs the frame up to an invertible left factor.
Its minors give finite equations of degree four over the integers.
This is a set-theoretic description. No claim about generators of the
scheme-theoretic Plücker ideal is needed.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix MvPolynomial

attribute [local irreducible] Matrix.det Matrix.inv

variable {K : Type} [CommRing K]

def reconstruct (x : Label → K) (I : Label) : Mat 4 8 K :=
  Matrix.of fun i j => x (Function.update I i j)

theorem reconstruct_delta (Y : Mat 4 8 K) (I : Label) :
    reconstruct (delta Y) I = (Y.submatrix id I).adjugate * Y := by
  ext i j
  change delta Y (Function.update I i j) = ((Y.submatrix id I).adjugate *ᵥ Y.col j) i
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, delta]
  congr 1
  ext a b
  by_cases h : b = i
  · subst b
    rw [Matrix.updateCol_self]
    simp [Matrix.col]
  · rw [Matrix.updateCol_ne h]
    simp [Function.update_of_ne h]

theorem reconstructed_minors (Y : Mat 4 8 K) (I J : Label) :
    delta (reconstruct (delta Y) I) J = delta Y I ^ 3 * delta Y J := by
  rw [reconstruct_delta]
  change ((Y.submatrix id I).adjugate * Y.submatrix id J).det = _
  rw [Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]
  rfl

def quartic (R : Type) [CommRing R] (I J : Label) : MvPolynomial Label R :=
  delta (reconstruct (X : Label → MvPolynomial Label R) I) J - X I ^ 3 * X J

theorem quartic_homogeneous (R : Type) [CommRing R] (I J : Label) :
    (quartic R I J).IsHomogeneous 4 := by
  refine IsHomogeneous.sub ?_ ((isHomogeneous_X_pow I 3).mul (isHomogeneous_X R J))
  rw [delta,Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ ?_
  intro σ _
  rw [← map_intCast (C : R →+* MvPolynomial Label R)]
  apply IsHomogeneous.C_mul
  have h : (∑ _ : Fin 4, (1 : ℕ)) = 4 := by simp
  have hp := IsHomogeneous.prod Finset.univ
    (fun i => X (R := R) (Function.update I (σ i) (J i))) (fun _ => 1)
    (fun _ _ => isHomogeneous_X _ _)
  rw [h] at hp
  exact hp

theorem map_quartic {L : Type} [CommRing L] (f : K →+* L) (I J : Label) :
    MvPolynomial.map f (quartic K I J) = quartic L I J := by
  have he : (reconstruct (X : Label → MvPolynomial Label K) I).map (MvPolynomial.map f) =
      reconstruct (X : Label → MvPolynomial Label L) I := by
    ext i j
    simp [reconstruct]
  rw [quartic, quartic, map_sub, map_mul, map_pow, map_X, map_X, delta, delta,
    RingHom.map_det_submatrix, he]

theorem eval_quartic (x : Label → K) (I J : Label) :
    eval x (quartic K I J) = delta (reconstruct x I) J - x I ^ 3 * x J := by
  have he : (reconstruct (X : Label → MvPolynomial Label K) I).map (eval x) =
      reconstruct x I := by
    ext i j
    simp [reconstruct]
  rw [quartic,map_sub,map_mul,map_pow,eval_X,eval_X,delta,delta,
    RingHom.map_det_submatrix,he]

theorem quartic_vanishes (Y : Mat 4 8 K) (I J : Label) :
    eval (delta Y) (quartic K I J) = 0 := by
  rw [eval_quartic, reconstructed_minors, sub_self]

theorem Full.delta_ne {Y : CFrame} (h : Full Y) : delta Y ≠ 0 := by
  obtain ⟨I,hI⟩ := h
  exact fun he => hI (congrFun he I)

def framePoint (Y : CFrame) (h : Full Y) : Projectivization ℂ (Label → ℂ) :=
  Projectivization.mk ℂ (delta Y) h.delta_ne

theorem framePoint_eq_iff {Y Z : CFrame} (hy : Full Y) (hz : Full Z) :
    framePoint Y hy = framePoint Z hz ↔ homogeneousAt Y = homogeneousAt Z := by
  rw [framePoint,framePoint,Projectivization.mk_eq_mk_iff' ℂ,homogeneousAt_eq_iff hz]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,?_,ht.symm⟩
    rintro rfl
    exact hy.delta_ne (ht.symm.trans (zero_smul _ _))
  · rintro ⟨t,-,ht⟩
    exact ⟨t,ht.symm⟩

/-- The actual image on projective points is cut out by integer equations. -/
theorem frame_image_iff (x : Label → ℂ) (hx : x ≠ 0) :
    (∃ (Y : CFrame) (h : Full Y), framePoint Y h = Projectivization.mk ℂ x hx) ↔
    ∀ I J, eval x (MvPolynomial.map (Int.castRingHom ℂ) (quartic ℤ I J)) = 0 := by
  simp only [map_quartic]
  constructor
  · rintro ⟨Y,h,hY⟩ I J
    obtain ⟨t,ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hx h.delta_ne).mp hY.symm
    rw [← ht,(quartic_homogeneous ℂ I J).eval_smul,quartic_vanishes,mul_zero]
  · intro h
    obtain ⟨I,hI⟩ := Function.ne_iff.mp hx
    change x I ≠ 0 at hI
    have he : delta (reconstruct x I) = x I ^ 3 • x := by
      funext J
      exact sub_eq_zero.mp ((eval_quartic x I J).symm.trans (h I J))
    have hf : Full (reconstruct x I) := by
      refine ⟨I,?_⟩
      rw [he,Pi.smul_apply,smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero 3 hI) hI
    exact ⟨_,hf,(Projectivization.mk_eq_mk_iff' ℂ _ _ hf.delta_ne hx).mpr ⟨_,he.symm⟩⟩

end Boundary.Pivot.Plucker
