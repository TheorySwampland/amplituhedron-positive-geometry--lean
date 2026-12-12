import Boundary.PointDimension
import Boundary.ComponentTest

/-!
# A.1 and P1 on projective points with their global Krull dimension

The child selector uses Mathlib's irreducible components and topological
Krull dimension on complex projective points. It takes no dimension or
component witness from the preferred chart. The real operation is performed
on the full space of real planes at every step, before restriction.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Set Filter Topology MvPolynomial Boundary.Affine

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

/-- Actual closed projective component and global dimension in the point space. -/
def DivisorAt (B : Mat 8 8 ℝ) (n : ℕ) (V : Cone) (S : Set Plane) (W : Cone) : Prop :=
  IsProjectiveComponent W.val (algebraicBoundary B V.val S) ∧
    topologicalKrullDim (ProjectivePoint W.val) = n

/-- The necessary real-region part of A.1 and P1. The omitted requirements
include a choice of orientation and all the canonical-form axioms. -/
def GlobalRequired (B : Mat 8 8 ℝ) : ℕ → Cone → Set Plane → Prop
  | 0, V, S => RegionAt B V.val S 0
  | n+1, V, S => RegionAt B V.val S (n+1) ∧ ∀ W, DivisorAt B n V S W →
      GlobalRequired B n W (subregion B V.val S W.val)

/-- Auxiliary relation for the proof of restriction. Neither a chart nor
this relation is supplied as a hypothesis in the global test. -/
structure Restriction (B : Mat 8 8 ℝ) (hB : B.det ≠ 0) (n : ℕ)
    (V : Cone) (P : Variety Idx) : Prop where
  complex : graph ⁻¹' V.val = zeroLocus ℂ P.asIdeal
  real : graphPoint B hB ⁻¹' realPart B V.val = realLocus P
  height : Order.height V = n
  localDim : dim P = n

variable {B : Mat 8 8 ℝ} {hB : B.det ≠ 0} {n : ℕ}
  {V : Cone} {S : Set Plane} {P Q : Variety Idx}

theorem grass_dimension :
    topologicalKrullDim (ProjectivePoint grass.val) = 16 := by
  rw [ProjectivePoint.dimension_cone, grass_height dimension_ambient]
  rfl

theorem initial_chart (hB : B.det ≠ 0) :
    Restriction B hB 16 grass (ambient Idx) := by
  refine ⟨?_,univ_chart hB,grass_height dimension_ambient,dimension_ambient⟩
  change graph ⁻¹' (univ : Set CFrame) = zeroLocus ℂ (⊥ : Ideal (Poly Idx))
  simp [MvPolynomial.zeroLocus_bot]

/-- Lift a local step to a global boundary component. The irreducible
closure has the required dimension in the entire projective topology,
and its induced real set pulls back to the prescribed affine child. -/
theorem Restriction.descend (h : Restriction B hB (n+1) V P)
    (r : RegularRegion P (graphPoint B hB ⁻¹' S) (n+1))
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
  have hpq : P < Q := r.boundary_strict.trans_le hq.1.le
  have hh := height_child h.complex hpq (by rw [h.height,Nat.cast_succ]) hd
  have hd' : topologicalKrullDim (ProjectivePoint (compact Q).val) = n := by
    rw [ProjectivePoint.dimension_cone,hh,WithBot.coe_natCast]
  exact ⟨⟨⟨hcomp.closed,hcomp.subset,hcomp.mem_components (projClosure_idem _)⟩,hd'⟩,
    ⟨compactify_chart Q,hreal,hh,hd⟩,
    induced_preimage (graphPoint_isOpenEmbedding B hB) h.real hreal S⟩

theorem GlobalRequired.restrict (g : GlobalRequired B n V S)
    (h : Restriction B hB n V P) :
    Required n P (graphPoint B hB ⁻¹' S) := by
  induction n generalizing P V S with
  | zero => exact RegionAt.restrict g hB h.real h.localDim
  | succ n ih =>
    have hr := g.1.restrict hB h.real h.localDim
    refine ⟨hr, ?_⟩
    intro Q hQ
    obtain ⟨hc,ht,he⟩ := h.descend hr hQ
    rw [he]
    exact ih (g.2 _ hc) ht

/-- The projective test for the one admissible size used in the counterexample. -/
def GlobalTest (Z : Data) : Prop :=
  GlobalRequired (headBlock Z) 16 grass (amplituhedron Z)

theorem global_to_affine {Z : Data} (hp : Positive Z) (h : GlobalTest Z) :
    Required 16 (ambient Idx) (region (normalized Z)) := by
  have hb := (headBlock_pos (n := 8) hp).ne'
  have hr := GlobalRequired.restrict h (initial_chart hb)
  rw [graphPoint_preimage_amplituhedron] at hr
  exact hr

theorem global_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ GlobalTest Z :=
  eventually_bothData.mono fun _ h =>
    ⟨h.1,fun hg => recursion_fails h.1 h.2.1 h.2.2 (global_to_affine h.1 hg)⟩

theorem global_open_family :
    ∃ U : Set Data, IsOpen U ∧ sample ∈ U ∧ ∀ Z ∈ U, Positive Z ∧ ¬ GlobalTest Z := by
  obtain ⟨U,hU,ho,hs⟩ := eventually_nhds_iff.mp global_near
  exact ⟨U,ho,hs,hU⟩

theorem global_counterexample {U : Set Data} (hu : RealZariskiOpen U) (hne : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ ¬ GlobalTest Z :=
  hu.meets hne global_near

theorem global_failure : ¬ GenericPositive GlobalTest := by
  rintro ⟨U,hu,hne,h⟩
  obtain ⟨Z,hZ,hp,ha⟩ := global_counterexample hu hne
  exact ha (h Z hZ hp)

/-- Only the positive matrices at the fixed size need to be compared to
any future complete formulation. There is no hypothesis on their genericity. -/
theorem global_transfer {G : ∀ k n : ℕ, Mat n (k+4) ℝ → Prop}
    (hi : ∀ Z : Data, Positive Z → G 4 10 Z → GlobalTest Z) : ¬ EverySize G := by
  intro h
  obtain ⟨U,ho,hn,hG⟩ := h 4 10 (by decide) (by decide)
  obtain ⟨Z,hz,hp,hf⟩ := global_counterexample ho hn
  exact hf (hi Z hp (hG Z hz hp))

end Boundary.Pivot.Plucker
