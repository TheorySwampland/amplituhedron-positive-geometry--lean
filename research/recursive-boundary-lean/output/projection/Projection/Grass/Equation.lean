import Projection.Grass.Space
import Projection.GenericInterior
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Equations and the full real locus in every positive rank

Generalize the adjugate proof in Boundary.PluckerEquation. The redundant
alternating labels allow finite degree-k equations over the integers.
The assertion is set-theoretic. No ideal generation claim is needed.
-/

noncomputable section

namespace Boundary.Projective

open Matrix MvPolynomial Set Projectivization

attribute [local irreducible] Matrix.det Matrix.inv

variable {k : ℕ}

section Ring

variable {K : Type} [CommRing K]

def detList (A : Mat k (k + 4) K) (I : Labels k) : K := (A.submatrix id I).det

def rebuild (x : Labels k → K) (I : Labels k) : Mat k (k+4) K :=
  Matrix.of fun i j => x (Function.update I i j)

theorem rebuild_detList (Y : Mat k (k+4) K) (I : Labels k) :
    rebuild (detList Y) I = (Y.submatrix id I).adjugate * Y := by
  ext i j
  change detList Y (Function.update I i j) = ((Y.submatrix id I).adjugate *ᵥ Y.col j) i
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, detList]
  congr 1
  ext a b
  by_cases h : b = i
  · subst b
    rw [Matrix.updateCol_self]
    simp [Matrix.col]
  · rw [Matrix.updateCol_ne h]
    simp [Function.update_of_ne h]

theorem rebuilt_minors (Y : Mat k (k+4) K) (I J : Labels k) :
    detList (rebuild (detList Y) I) J = detList Y I ^ (k - 1) * detList Y J := by
  rw [rebuild_detList]
  change ((Y.submatrix id I).adjugate * Y.submatrix id J).det = _
  rw [Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]
  rfl

def relation (R : Type) [CommRing R] (I J : Labels k) : MvPolynomial (Labels k) R :=
  detList (rebuild (X : Labels k → MvPolynomial (Labels k) R) I) J - X I ^ (k - 1) * X J

theorem relation_homogeneous (hk : 1 ≤ k) (R : Type) [CommRing R] (I J : Labels k) :
    (relation R I J).IsHomogeneous k := by
  have h : (X I ^ (k - 1) * X J : MvPolynomial (Labels k) R).IsHomogeneous k := by
    simpa only [Nat.sub_add_cancel hk] using (isHomogeneous_X_pow I (k - 1)).mul (isHomogeneous_X R J)
  refine IsHomogeneous.sub ?_ h
  rw [detList,Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ ?_
  intro σ _
  rw [← map_intCast (C : R →+* MvPolynomial (Labels k) R)]
  apply IsHomogeneous.C_mul
  have h : (∑ _ : Fin k, (1 : ℕ)) = k := by simp
  have hp := IsHomogeneous.prod Finset.univ
    (fun i => X (R := R) (Function.update I (σ i) (J i))) (fun _ => 1)
    (fun _ _ => isHomogeneous_X _ _)
  rw [h] at hp
  exact hp

theorem map_relation {L : Type} [CommRing L] (f : K →+* L) (I J : Labels k) :
    MvPolynomial.map f (relation K I J) = relation L I J := by
  have he : (rebuild (X : Labels k → MvPolynomial (Labels k) K) I).map (MvPolynomial.map f) =
      rebuild (X : Labels k → MvPolynomial (Labels k) L) I := by
    ext i j
    simp [rebuild]
  rw [relation, relation, map_sub, map_mul, map_pow, map_X, map_X, detList, detList,
    RingHom.map_det_submatrix, he]

theorem eval_relation (x : Labels k → K) (I J : Labels k) :
    eval x (relation K I J) = detList (rebuild x I) J - x I ^ (k - 1) * x J := by
  have he : (rebuild (X : Labels k → MvPolynomial (Labels k) K) I).map (eval x) =
      rebuild x I := by
    ext i j
    simp [rebuild]
  rw [relation,map_sub,map_mul,map_pow,eval_X,eval_X,detList,detList,
    RingHom.map_det_submatrix,he]

theorem relation_vanishes (Y : Mat k (k+4) K) (I J : Labels k) :
    eval (detList Y) (relation K I J) = 0 := by
  rw [eval_relation, rebuilt_minors, sub_self]

end Ring

theorem range_iff_equations {K : Type} [Field K] (hk : 1 ≤ k)
    (x : Projectivization K (Labels k → K)) :
    x ∈ Set.range encode ↔ ∀ I J, eval x.rep (relation K I J) = 0 := by
  rw [mem_range_encode]
  constructor
  · rintro ⟨A,ha,rfl⟩ I J
    exact (homogeneous_vanish ha (relation_homogeneous hk K I J)).mpr (relation_vanishes A I J)
  · intro h
    obtain ⟨I,hI⟩ := Function.ne_iff.mp x.rep_ne_zero
    change x.rep I ≠ 0 at hI
    have he : minors (rebuild x.rep I) = x.rep I ^ (k-1) • x.rep := by
      funext J
      exact sub_eq_zero.mp ((eval_relation x.rep I J).symm.trans (h I J))
    have hn : minors (rebuild x.rep I) ≠ 0 := by
      rw [he]
      exact smul_ne_zero (pow_ne_zero _ hI) x.rep_ne_zero
    exact ⟨_,hn,((mk_eq_mk_iff' K _ _ _ x.rep_ne_zero).mpr ⟨_,he.symm⟩).trans (mk_rep _)⟩

theorem grass_equations (hk : 1 ≤ k) (x : CLine (Labels k)) :
    x ∈ grass k ↔ ∀ I J, eval x.rep (MvPolynomial.map (Int.castRingHom ℂ) (relation ℤ I J)) = 0 := by
  rw [grass_eq_range,range_iff_equations hk]
  simp only [map_relation]

theorem grass_defined (hk : 1 ≤ k) : definedOverReal (grass k) := by
  classical
  refine ⟨Finset.univ.image (fun t : Labels k × Labels k => relation ℝ t.1 t.2),?_,?_⟩
  · intro p hp
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨k,relation_homogeneous hk _ _ _⟩
  · intro x
    rw [grass_eq_range,range_iff_equations hk]
    simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies,map_relation,Prod.forall]

theorem real_grass_eq (hk : 1 ≤ k) :
    real (grass k) = Set.range (encode (K := ℝ) (k := k)) := by
  ext x
  rw [real,mem_preimage,grass_eq_range,range_iff_equations hk,range_iff_equations hk]
  apply forall_congr' fun I => forall_congr' fun J => ?_
  have h := real_vanish x.rep_ne_zero (relation_homogeneous hk ℝ I J)
  rwa [mk_rep,map_relation] at h

def realHomeomorph (hk : 1 ≤ k) : Gr ℝ k ≃ₜ real (grass k) :=
  encode_closed.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (real_grass_eq hk).symm)

theorem realHomeomorph_apply (hk : 1 ≤ k) (W : Gr ℝ k) :
    (realHomeomorph hk W).val = encode W := rfl

def realEquiv (hk : 1 ≤ k) : GrMod ℝ k ≃ real (grass k) :=
  (moduleEquiv ℝ k).symm.trans (realHomeomorph hk).toEquiv

theorem realEquiv_apply (hk : 1 ≤ k) (W : GrMod ℝ k) :
    (realEquiv hk W).val = encode ((moduleEquiv ℝ k).symm W) := rfl

end Boundary.Projective
