import Boundary.ActualTrace
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# What changes if one keeps only full-dimensional manifold patches?

The original interior in A.1 is relative to all real points. As a comparison,
one may retain just points lying on some n-dimensional manifold subset of
that interior and then take closure. This file proves a strict difference at
the fourth cut. It does not assert that any modified recursion succeeds.
-/

noncomputable section

namespace Boundary.Pivot

open Set Filter Topology Boundary.Affine FourStep

attribute [local irreducible] Positive Matrix.det normalized Matrix.inv
set_option maxRecDepth 4096

/-- Allow arbitrary manifold subsets, even ones not relatively open in S. -/
def chartPoints (n : ℕ) (S : Set Coord) : Set Coord :=
  {x | ∃ T : Set Coord, T ⊆ S ∧ x ∈ T ∧ Nonempty (ChartedSpace (Fin n → ℝ) T)}

/-- A hypothetical modification of the last closure operation only. -/
def chartClosure (n : ℕ) (A S : Set Coord) : Set Coord :=
  A ∩ closure (chartPoints n (ri A S))

theorem chartPoints_subset (n : ℕ) (S : Set Coord) : chartPoints n S ⊆ S := by
  rintro x ⟨T,hT,hx,-⟩
  exact hT hx

theorem chartPoints_nonempty {S : Set Coord} {n : ℕ} (h : HasPatch S n) :
    (chartPoints n S).Nonempty := by
  obtain ⟨U,-,V,hv,⟨v,hv'⟩,⟨e⟩⟩ := h
  let x := e.symm ⟨v,hv'⟩
  let nv : Nonempty V := ⟨⟨v,hv'⟩⟩
  let cv : ChartedSpace (Fin n → ℝ) V := hv.isOpenEmbedding_subtypeVal.singletonChartedSpace
  exact ⟨x.val,S ∩ U,inter_subset_left,x.property,⟨e.symm.chartedSpace⟩⟩

theorem closed_real_boundary {P : Variety Idx} {S : Set Coord}
    (hs : IsClosed S) (ht : S ⊆ realLocus P) : IsClosed (Affine.boundary P S) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hbs : Affine.boundary P S ⊆ S := fun _ hb => hb.1
  have h : x ∈ S := closure_minimal hbs hs hx
  refine ⟨h,?_⟩
  intro hi
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ realLocus P → y ∈ S :=
    eventually_nhdsWithin_iff.mp hi.2
  obtain ⟨y,hy,hz⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    hnear.eventually_nhds).exists
  exact hy.2 ⟨ht hy.1,eventually_nhdsWithin_iff.mpr hz⟩

theorem chartClosure_nonempty {P Q : Variety Idx} {S : Set Coord} {n : ℕ}
    (hs : IsClosed S) (ht : S ⊆ realLocus P)
    (h : HasPatch (ri (realLocus Q) (induced P S Q)) n) :
    (chartClosure n (realLocus Q) (realLocus Q ∩ Affine.boundary P S)).Nonempty := by
  let A := realLocus Q
  let D := A ∩ Affine.boundary P S
  have hd : IsClosed D := (realLocus_closed Q).inter (closed_real_boundary hs ht)
  have hr : ri A D ⊆ D := fun _ hy => mem_of_mem_nhdsWithin hy.1 hy.2
  have hsub : induced P S Q ⊆ D := fun _ hx => closure_minimal hr hd hx.2
  obtain ⟨x,T,hT,hx,ha⟩ := chartPoints_nonempty h
  exact ⟨x,(hT hx).1,subset_closure ⟨T,fun _ hy =>
    ⟨(hT hy).1,Filter.mem_of_superset (hT hy).2 hsub⟩,hx,ha⟩⟩

theorem outside_chart_closure {n : ℕ} (hn : 8 < n) {p : Coord}
    {S : Set Coord} (hz : ∀ᶠ y in 𝓝 p, y ∈ S → central y) :
    p ∉ closure (chartPoints n S) := by
  obtain ⟨U,hU,ho,hp⟩ := eventually_nhds_iff.mp hz
  intro hc
  obtain ⟨x,⟨T,ht,hx,⟨atlas⟩⟩,hu⟩ :=
    ((mem_closure_iff_frequently.mp hc).and_eventually (ho.eventually_mem hp)).exists
  apply chart_patch_contradiction hn T hx bottomEight continuous_bottomEight U ho hu
  exact bottomEight_injOn_central.mono fun y hy => hU y hy.2 (ht hy.1)

theorem chartClosure_ssubset {P Q : Variety Idx} {S : Set Coord} {p : Coord}
    {n : ℕ} (hn : 8 < n) (hp : p ∈ realLocus Q)
    (hz : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → central y)
    (hb : ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary P S) :
    let A := realLocus Q
    let D := A ∩ Affine.boundary P S
    p ∈ ri A (induced P S Q) ∧ p ∉ chartClosure n A D ∧
      chartClosure n A D ⊂ induced P S Q := by
  intro A D
  have hi := mem_ri_induced_of_local_boundary hp
    ((hz.and hb).mono fun _ hy h => hy.2 (hy.1 h))
  have hn' : p ∉ chartClosure n A D := fun h =>
    outside_chart_closure hn (S := ri A D) (p := p)
      (hz.mono fun _ hy ht => hy ht.1) h.2
  exact ⟨hi,hn',inter_subset_inter_right _ (closure_mono (chartPoints_subset _ _)),
    fun h => hn' (h (mem_of_mem_nhdsWithin hi.1 hi.2))⟩

def fourthFiltered {M : Data} (hM : Positive M) (hi : InBasis M) : Set Coord :=
  let W := window hM hi
  let A := realLocus (W.face walls)
  chartClosure 12 A (A ∩ Affine.boundary (W.face third) (S₃ W (region M)))

/-- Fix the first three traces without any successful-recursion assumption. -/
def FilterDifference (M : Data) : Prop :=
  ∀ (hM : Positive M) (hi : InBasis M),
    (fourthFiltered hM hi).Nonempty ∧
    referencePoint ∈ fourthInterior hM hi ∧ referencePoint ∉ fourthFiltered hM hi ∧
      fourthFiltered hM hi ⊂ S₄ (window hM hi) (region M)

theorem filter_difference {M Z : Data} (hZ : Positive Z) (he : M = normalized Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) : FilterDifference M := by
  intro hM hi
  have hb := boundary_of_trace hM hi hZ he ho
  let Q := (window hM hi).face walls
  have hQ : Q.asIdeal = equations (Reach.fourthChart (normalized Z)) := by
    have hw : (window hM hi).patch walls = Reach.fourthChart M :=
      Set.ext fun y => fourth_patch hM hi (y := y)
    rw [← he]
    exact congrArg equations hw
  have hr : ∀ᶠ y in 𝓝 referencePoint, y ∈ realLocus Q → rowEquations (leafNine Z) (leafTen Z) y := by
    apply eventually_rowEquations_of_fourLeafRows hQ _ ho.self_of_nhds.valid_referencePoint
    rintro _ ⟨a,b,x,_,hp,rfl⟩
    exact fourLeafRows_normalized_sparse hZ hp
  have hh : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), centralGraph g ∈ realLocus Q :=
    hc.mono fun _ hg => closure_minimal (subset_realLocus_iff.mpr hQ.le)
      (realLocus_closed Q) (hg.mem_fourthChart_closure hZ)
  have hs : IsClosed (S₃ (window hM hi) (region M)) :=
    (realLocus_closed _).inter isClosed_closure
  refine ⟨chartClosure_nonempty hs (fun _ h => h.1)
    ((two_patches hZ he ho hc) hM hi).2.2.1,?_⟩
  exact chartClosure_ssubset (by decide : 8 < 12) (referencePoint_mem_of_eventually hh)
    (eventually_central_of_rowEquations ho.self_of_nhds.valid_referencePoint hr) hb

theorem open_filter_difference :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ Positive (normalized Z) ∧
      InBasis (normalized Z) ∧ FilterDifference (normalized Z) :=
  eventually_bothData.mono fun _ h => ⟨h.1,normalized_positive (n := 8) h.1,
    headBlock_normalized (n := 8) h.1,filter_difference h.1 rfl h.2.1 h.2.2⟩

end Boundary.Pivot
