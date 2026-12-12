import Projection.Normal.Graph
import Projection.Face

/-!
# A failure of the A.2 condition on a standard affine chart

Locate the failure at the projective image of a specified real point.
The affine ring is the one in Canonical.Normal, and the localization uses
the kernel of evaluation at the coordinate ratios of that same point.
-/

noncomputable section

namespace Boundary.Normal

open Set Projective Projectivization Canonical MvPolynomial Boundary.Affine Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {ι : Type} {V : Set (CLine ι)} {S : Set (Point ι)} {p : Point ι}

def BadPoint (V : Set (CLine ι)) (x : RLine ι) : Prop :=
  ∃ i, Projective.inclusion x ∈ V ∩ affineOpen i ∧
    IsDomain (ChartRing V i) ∧ ¬ IsIntegrallyClosed (ChartRing V i) ∧
    ∃ P : Variety ι, P.asIdeal = vanishingIdeal ℂ (affinePart V i) ∧
      ∃ hp : affine i x ∈ realLocus P, ¬ IsIntegrallyClosed (LocalRingAt hp)

theorem BadPoint.chart {x : RLine ι} (h : BadPoint V x) : BadChart V := by
  obtain ⟨i,hx,hi,hn,_⟩ := h
  exact ⟨i,⟨_,hx⟩,hi,hn⟩

theorem BadPoint.not_normal {x : RLine ι} (h : BadPoint V x) : ¬ Canonical.Normal V :=
  h.chart.not_normal

theorem Square.local_failure (h : Square S p) {P : Variety ι} (he : P.asIdeal = equations S) :
    ∃ hp : p ∈ realLocus P, ¬ IsIntegrallyClosed (LocalRingAt hp) := by
  obtain ⟨hp,A,d,D,⟨x,hx,hn⟩,hs,hneg⟩ := h
  have hc := subset_realLocus_iff.mpr he.le
  have heq : realPoly P (A ^ 2 - D * d ^ 2) = 0 := by
    apply realPoly_zero he
    intro y hy
    rw [map_sub,map_pow,map_mul,map_pow,hs y hy,sub_self]
  rw [map_sub,map_pow,map_mul,map_pow,sub_eq_zero] at heq
  exact ⟨hc hp,not_normal_real_square he (hc hp) (realPoly_ne (hc hx) hn) heq hneg⟩

local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

theorem Generates.bad_point (h : Generates S V) (hi : IsIrreducible V)
    {v : Point ι} (hv : v ≠ 0) (hm : mk ℝ v hv ∈ real V) {i : ι} (hn : v i ≠ 0)
    (hs : Square (sectionSet i S) (sectionAt i v)) : BadPoint V (mk ℝ v hv) := by
  obtain ⟨hne,hd,hr⟩ := h.chart_failure hi hs
  have hmem : Projective.inclusion (mk ℝ v hv) ∈ affineOpen i := by
    rw [Projective.inclusion,map_mk,mk_mem_affineOpen_iff]
    exact Complex.ofReal_ne_zero.mpr hn
  let P : Variety ι := ⟨vanishingIdeal ℂ (affinePart V i),prime_chart hi hne⟩
  refine ⟨i,⟨hm,hmem⟩,hd,hr,P,rfl,?_⟩
  have he : affine i (mk ℝ v hv) = sectionAt i v := by
    rw [affine_mk]
    funext j
    exact div_eq_inv_mul _ _
  rw [← he] at hs
  exact hs.local_failure (h.ideal i)

variable {B : Mat 8 8 ℝ} {hB : B.det ≠ 0} {n : ℕ}
  {P : Variety Idx} {Y : Cone} {R : Set Plane} {U T : Set Coord} {q : Coord}

theorem original_embed (B : Mat 8 8 ℝ) (hB : B.det ≠ 0) (q : Coord) :
    embed (graphPoint B hB q) =
      mk ℝ (original B q) ((original_frame hB).nonzero q) :=
  embed_frame ⟨lift (unflatten q) * B,lift_original_rank _ _ hB⟩

theorem trace_failure (h : ABL.ChartTrace B hB n Y R P U)
    (hP : P.asIdeal = equations T) (hs : Square (realLocus P) q) :
    BadPoint (model Y.val) (embed (graphPoint B hB q)) := by
  have hg : Generates (original B '' realLocus P) (model Y.val) := by
    obtain ⟨W,hw,he⟩ := h.geometry
    rw [he]
    exact original_generates hw hP
  have hm : embed (graphPoint B hB q) ∈ real (model Y.val) := by
    rw [real_model]
    exact ⟨_,show q ∈ graphPoint B hB ⁻¹' ABL.real Y by rw [h.points];exact hs.1,rfl⟩
  rw [original_embed] at hm ⊢
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((original_frame hB).nonzero q)
  exact hg.bad_point (model_irreducible Y) _ hm hi (hs.transport hP (original_frame hB) hi)

end Boundary.Normal
