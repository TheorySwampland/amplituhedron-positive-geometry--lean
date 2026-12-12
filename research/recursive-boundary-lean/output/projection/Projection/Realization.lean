import Projection.Path
import Boundary.RealEquations
import Boundary.FaceDensity

/-!
# A real field of definition and a dense interior for each selected child

Recover the complex component as the projective Zariski closure of its own
assigned real interior. This also supplies a finite homogeneous presentation
over the reals in increasing Plücker coordinates.
-/

noncomputable section

namespace Boundary.ABL

open Set MvPolynomial Topology Boundary.Affine Pivot Pivot.Plucker

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {B : Mat 8 8 ℝ} {hB : B.det ≠ 0} {n : ℕ} {P : Variety Idx}
  {X : Cone} {S : Set Plane} {T : Set Coord}

def generatedByInterior (X : Cone) (S : Set Plane) : Prop :=
  projClosure (toComplex '' ambientFrames 1 (inside (real X) S)) = X.val

theorem frame_mem (X : Cone) (A : Frame) {p : Plane} (hp : p ∈ real X)
    (he : rowSpace A = p.space) : toComplex A ∈ X.val := by
  obtain ⟨Y,hy,ht⟩ := hp
  rw [Matrix.mul_one] at hy
  obtain ⟨U,hu⟩ := rowSpace_le_iff.mp (he.trans hy.symm).le
  rw [← hu,← X.property.1]
  intro d F hf hv
  have hm : toComplex (U * Y) = U.map Complex.ofRealHom * toComplex Y := Matrix.map_mul
  rw [hm,delta_mul_left,hf.eval_smul,hv _ ht,mul_zero]

theorem real_interior_subset (X : Cone) (S : Set Plane) :
    projClosure (toComplex '' ambientFrames 1 (inside (real X) S)) ⊆ X.val := by
  refine (projClosure_min ?_).trans X.property.1.le
  rintro _ ⟨A,⟨p,hp,he⟩,rfl⟩
  rw [inside_eq] at hp
  rw [Matrix.mul_one] at he
  exact frame_mem X A hp.1 he

theorem ChartTrace.generated (h : ChartTrace B hB n X S P T)
    (ht : P.asIdeal = equations (ri (realLocus P) T)) : generatedByInterior X S := by
  refine Subset.antisymm (real_interior_subset X S) ?_
  obtain ⟨V,hv,hX⟩ := h.geometry
  let D := inside (real X) S
  have he : traceReal (ambientFrames B D) = ri (realLocus P) T :=
    (traceReal_ambientFrames B hB D).trans h.interior
  let A := toComplex '' ambientFrames B D
  have ha : graph ⁻¹' projClosure A = graph ⁻¹' V.val := by
    rw [hv.complex,projective_affine_trace,he,← ht]
  have hn : (graph ⁻¹' V.val).Nonempty := by
    rw [hv.complex,← compactify_chart]
    exact compactify_meets P
  have hsub : V.val ⊆ projClosure A := by
    intro Y hy d F hf hF
    have hs : Vanishes A F := hF
    apply V.property.2.vanishes_of_chart V.property.1 hn hf _ Y hy
    rw [← ha]
    exact (hs.closure hf).mono (Set.image_preimage_subset _ _)
  have hm := move_mono (complexBasis B) hsub
  rw [move_closure (complexBasis_det hB)] at hm
  change X.val ⊆ projClosure (toComplex '' ambientFrames 1 D)
  rw [representatives_change hB]
  exact (show X.val = move (complexBasis B) V.val from congrArg Subtype.val hX).le.trans hm

theorem generatedByInterior.real_equations (h : generatedByInterior X S) :
    DefinedOverReal X.val := by
  rw [← (show projClosure (toComplex '' ambientFrames 1 (inside (real X) S)) = X.val from h)]
  exact real_closure_defined _

structure RealFace (n : ℕ) (X : Cone) (S : Set Plane) : Prop where
  dimension : topologicalKrullDim (ProjectivePoint X.val) = n
  real_equations : DefinedOverReal X.val
  generated : generatedByInterior X S
  patch : Patch (inside (real X) S) n

theorem ChartTrace.real_face {W : Window Idx} {K J : Finset Idx} {R : Set Coord}
    (h : ChartTrace B hB n X S (W.face J) T)
    (ho : Orthant W K R) (hf : Follows W K R J (W.face J) T) :
    RealFace n X S := by
  obtain ⟨V,hv,hX⟩ := h.geometry
  have hg := h.generated (ho.face_generated hf)
  refine ⟨?_,hg.real_equations,hg,?_⟩
  · rw [hX,move_dimension,ProjectivePoint.dimension_cone,hv.height,WithBot.coe_natCast]
  · apply Patch.of_chart (graphPoint_isOpenEmbedding B hB)
    rw [h.interior]
    exact ho.active_patch hf hv.localDim

end Boundary.ABL
