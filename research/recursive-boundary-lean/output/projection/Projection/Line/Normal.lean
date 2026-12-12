import Projection.Line.Boundary
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # The affine chart rings of the complex projective line -/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Projective Projectivization MvPolynomial

def restrictRing (i : Fin 2) : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
  (aeval (R := ℂ) fun j => if j = i then (1 : Polynomial ℂ) else Polynomial.X).toRingHom

theorem restrict_surjective (i : Fin 2) : Function.Surjective (restrictRing i) := by
  intro p
  have hc (a : ℂ) : restrictRing i (C a) = Polynomial.C a := by
    simp [restrictRing,Polynomial.algebraMap_eq]
  have hx : restrictRing i (X (other i)) = Polynomial.X := by simp [restrictRing]
  induction p using Polynomial.induction_on with
  | C a => exact ⟨_,hc a⟩
  | add _ _ hp hq =>
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := hq
    exact ⟨_,map_add _ p q⟩
  | monomial n a _ =>
    exact ⟨C a * X (other i) ^ (n+1),by rw [map_mul,map_pow,hc,hx]⟩

theorem restrict_ker (i : Fin 2) :
    vanishingIdeal ℂ (affinePart (univ : Set (P ℂ)) i) = RingHom.ker (restrictRing i) := by
  ext F
  rw [mem_vanishingIdeal_iff,RingHom.mem_ker]
  change (∀ x ∈ affinePart (univ : Set (P ℂ)) i, eval x F = 0) ↔ poly i F = 0
  constructor
  · intro h
    apply Polynomial.funext
    intro z
    have e := eval_poly i F (param i (vec z)) (param_mem _ _)
    rw [coord_param,vec_apply] at e
    exact e.trans ((h _ ⟨_,⟨mem_univ _,param_mem _ _⟩,rfl⟩).trans Polynomial.eval_zero.symm)
  · rintro h _ ⟨x,hx,rfl⟩
    rw [← eval_poly i F x hx.2,h,Polynomial.eval_zero]

def lineRing (i : Fin 2) : ChartRing (univ : Set (P ℂ)) i ≃+* Polynomial ℂ := by
  unfold ChartRing
  rw [restrict_ker]
  exact RingHom.quotientKerEquivOfSurjective (restrict_surjective i)

theorem normal_line : Normal (univ : Set (P ℂ)) :=
  fun i _ => ⟨(lineRing i).isDomain_iff.mpr inferInstance,
    IsIntegrallyClosed.of_equiv (lineRing i).symm⟩

theorem segment_geometry (normal : Bool) : Geometry normal 1 univ segment := by
  refine ⟨⟨∅,by simp,by simp⟩,irreducible_line,?_,⟨_,axis_mem_segment 0⟩,
    fun _ _ => mem_univ _,segment_closed,segment_signs,segment_regular,fun _ => normal_line⟩
  exact dimension_line.trans (Nat.cast_one.symm)

end Boundary.Canonical.Line
