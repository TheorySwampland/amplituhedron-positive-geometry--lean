import Boundary.Atlas6

/-!
# Lift an actual child without assuming that the parent is a manifold

The given component relation already includes the strict drop in dimension.
Containment of the parent region in its real locus is the only real-region
hypothesis needed for this passage from a chart to projective space.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Set Topology MvPolynomial Boundary.Affine

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {B : Mat 8 8 ℝ} {hB : B.det ≠ 0} {n : ℕ} {P Q : Variety Idx}
  {V : Cone} {S : Set Plane}

theorem Restriction.lift_component (h : Restriction B hB (n+1) V P)
    (r : graphPoint B hB ⁻¹' S ⊆ realLocus P)
    (hq : Component P (graphPoint B hB ⁻¹' S) Q) :
    DivisorAt B n V S (compact Q) ∧ Restriction B hB n (compact Q) Q ∧
      induced P (graphPoint B hB ⁻¹' S) Q =
        graphPoint B hB ⁻¹' subregion B V.val S (compact Q).val := by
  have hm : (equations (graphPoint B hB ⁻¹' realBoundary B V.val S)).IsMinimalPrime Q.asIdeal := by
    rw [realBoundary, ← boundary_preimage (graphPoint_isOpenEmbedding B hB) h.real]
    exact hq.1
  obtain ⟨hcomp,hreal⟩ := actual_component B hB _ Q hm
  have hd : dim Q = n := by
    have he := hq.2.trans h.localDim
    rw [Nat.cast_succ] at he
    exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp he.le)
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp he.ge)
  have hr : Affine.boundary P (graphPoint B hB ⁻¹' S) ⊆ realLocus P := fun _ hx => r hx.1
  have hpq : P < Q := by
    apply lt_of_le_of_ne ((subset_realLocus_iff.mp hr).trans hq.1.le : P.asIdeal ≤ Q.asIdeal)
    intro he
    have he' : P = Q := PrimeSpectrum.ext he
    have hne : (↑(n+1) : ℕ∞) ≠ n := by exact_mod_cast Nat.succ_ne_self n
    exact hne (h.localDim.symm.trans ((congrArg dim he').trans hd))
  have hh := height_child h.complex hpq (by rw [h.height,Nat.cast_succ]) hd
  have hd' : topologicalKrullDim (ProjectivePoint (compact Q).val) = n := by
    rw [ProjectivePoint.dimension_cone,hh,WithBot.coe_natCast]
  exact ⟨⟨⟨hcomp.closed,hcomp.subset,hcomp.mem_components (projClosure_idem _)⟩,hd'⟩,
    ⟨compactify_chart Q,hreal,hh,hd⟩,
    induced_preimage (graphPoint_isOpenEmbedding B hB) h.real hreal S⟩

end Boundary.Pivot.Plucker

namespace Boundary.ABL

open Set Topology Boundary.Affine Pivot Pivot.Plucker

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

/-- Agreement with a chart for both the complex variety and the full real
trace. The global pair on the left is in the original coordinates. -/
structure ChartTrace (B : Mat 8 8 ℝ) (hB : B.det ≠ 0) (n : ℕ)
    (X : Cone) (S : Set Plane) (P : Variety Idx) (T : Set Coord) : Prop where
  geometry : ∃ V, Restriction B hB n V P ∧ X = moveCone (complexBasis_det hB) V
  trace : graphPoint B hB ⁻¹' S = T
  contained : T ⊆ realLocus P

variable {B : Mat 8 8 ℝ} {hB : B.det ≠ 0} {n : ℕ} {P Q : Variety Idx}
  {X : Cone} {S : Set Plane} {T : Set Coord}

theorem ChartTrace.points (h : ChartTrace B hB n X S P T) :
    graphPoint B hB ⁻¹' real X = realLocus P := by
  obtain ⟨V,hv,rfl⟩ := h.geometry
  change graphPoint B hB ⁻¹' realPart 1 (move (complexBasis B) V.val) = _
  rw [realPart_change hB,hv.real]

theorem ChartTrace.interior (h : ChartTrace B hB n X S P T) :
    graphPoint B hB ⁻¹' inside (real X) S = ri (realLocus P) T := by
  rw [inside_eq,← ri_preimage (graphPoint_isOpenEmbedding _ _),h.points,h.trace]

theorem ChartTrace.boundary (h : ChartTrace B hB n X S P T) :
    graphPoint B hB ⁻¹' boundarySet X S = Affine.boundary P T := by
  rw [boundarySet,preimage_sdiff,h.interior,h.trace,Affine.boundary]

theorem ChartTrace.descend (h : ChartTrace B hB (n+1) X S P T) (hq : Component P T Q) :
    ∃ Y, child X S Y n ∧ ChartTrace B hB n Y (boundaryPiece X S Y) Q (induced P T Q) := by
  obtain ⟨⟨V,hv,rfl⟩,rfl,ht⟩ := h
  obtain ⟨hc,hR,he⟩ := hv.lift_component ht hq
  refine ⟨moveCone (complexBasis_det hB) (compact Q),
    (child_iff _ _ _ _).mpr (hc.change hB),⟨⟨compact Q,hR,rfl⟩,?_,fun _ hx => hx.1⟩⟩
  rw [boundaryPiece_eq]
  change graphPoint B hB ⁻¹' subregion 1 (move (complexBasis B) V.val) S
    (move (complexBasis B) (compact Q).val) = _
  rw [subregion_change hB,he]

theorem init_trace {Z : Data} (hp : Positive Z) :
    ChartTrace (headBlock Z) (headBlock_pos (n := 8) hp).ne' 16 grass (tree Z)
      (ambient Idx) (region (normalized Z)) := by
  have hb := (headBlock_pos (n := 8) hp).ne'
  refine ⟨⟨grass,initial_chart hb,(move_grass (complexBasis_det hb)).symm⟩,?_,?_⟩
  · rw [tree_eq,graphPoint_preimage_amplituhedron]
    rfl
  · rw [ambient_real]
    exact subset_univ _

end Boundary.ABL
