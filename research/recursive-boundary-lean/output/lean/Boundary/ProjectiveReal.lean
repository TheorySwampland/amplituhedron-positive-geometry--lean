import Boundary.PivotTopology
import Boundary.ProjectiveComponent

/-!
# Matching the real Grassmannian and the chart of a complex component

Frames in this file are expressed in the ambient basis whose matrix is B.
The real planes are represented in the original coordinates.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix MvPolynomial Set

attribute [local irreducible] Matrix.det Matrix.inv

/-- All real representatives, in basis B, of a family of original planes. -/
def ambientFrames (B : Mat 8 8 ℝ) (S : Set Plane) : Set Frame :=
  {Y | ∃ V ∈ S, rowSpace (Y * B) = V.space}

theorem traceReal_ambientFrames (B : Mat 8 8 ℝ) (h : B.det ≠ 0) (S : Set Plane) :
    traceReal (ambientFrames B S) = graphPoint B h ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨Y, ⟨V, hV, he⟩, hp, rfl⟩
    have hv : graphPoint B h (flatten (coord Y)) = V := by
      apply Plane.ext
      exact (rowSpace_mul_right ((rowSpace_eq_lift_iff Y (coord Y)).mpr ⟨hp, rfl⟩) B).symm.trans he
    exact show graphPoint B h (flatten (coord Y)) ∈ S from hv.symm ▸ hV
  · intro hx
    exact ⟨lift (unflatten x), ⟨graphPoint B h x, hx, rfl⟩, by simp, by
      rw [coord_lift]
      rfl⟩

/-- Real locus defined using all real frame representatives, without deleting
the singular locus. -/
def realPart (B : Mat 8 8 ℝ) (W : Set CFrame) : Set Plane :=
  {V | ∃ Y : Frame, rowSpace (Y * B) = V.space ∧ toComplex Y ∈ W}

theorem chart_realPart (B : Mat 8 8 ℝ) (h : B.det ≠ 0) (P : Affine.Variety Idx) :
    graphPoint B h ⁻¹' realPart B (compactify P) = Affine.realLocus P := by
  ext x
  change _ ↔ Affine.cx x ∈ zeroLocus ℂ P.asIdeal
  rw [← compactify_chart]
  constructor
  · rintro ⟨Y, he, hy⟩
    change rowSpace (Y * B) = rowSpace (lift (unflatten x) * B) at he
    have hs := rowSpace_mul_right he B⁻¹
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h),
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)] at hs
    obtain ⟨hp, hx⟩ := (rowSpace_eq_lift_iff _ _).mp hs
    rw [toComplex_factor Y hp, hx] at hy
    have hu : ((piv Y).map Complex.ofRealHom).det ≠ 0 := by
      intro hh
      exact (Complex.ofReal_ne_zero.mpr hp) ((Complex.ofRealHom.map_det (piv Y)).trans hh)
    exact graph_mem_of_mul (projClosure_idem _) hu hy
  · intro hx
    refine ⟨lift (unflatten x), rfl, ?_⟩
    rw [complex_graph]
    exact hx

theorem actual_component (B : Mat 8 8 ℝ) (h : B.det ≠ 0) (S : Set Plane)
    (P : Affine.Variety Idx)
    (hP : (Affine.equations (graphPoint B h ⁻¹' S)).IsMinimalPrime P.asIdeal) :
    MaximalComponent (compactify P) (projClosure (toComplex '' ambientFrames B S)) ∧
    graphPoint B h ⁻¹' realPart B (compactify P) = Affine.realLocus P := by
  refine ⟨projective_component_of_real_minimal_prime P ?_, chart_realPart B h P⟩
  rw [traceReal_ambientFrames B h]
  exact hP

end Boundary.Pivot.Plucker
