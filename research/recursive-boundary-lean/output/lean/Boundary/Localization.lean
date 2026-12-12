import Boundary.Separation
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.LocalAtTarget

/-!
# Locality of the real part of ABL A.1

The ambient space here can be any topological space. An affine chart is
used only through its open embedding into that space. None of the results
identify the algebraic components or their complex dimensions.
-/

noncomputable section

open Set Filter Topology

namespace Boundary.Affine

section Relative

variable {X : Type*} [TopologicalSpace X]

/-- In the whole real locus, the ambient-set formula is ordinary interior
in the subtype topology. -/
theorem ri_subtype (A S : Set X) :
    (Subtype.val : A → X) ⁻¹' ri A S = interior ((Subtype.val : A → X) ⁻¹' S) := by
  ext x
  rw [mem_preimage, mem_interior_iff_mem_nhds]
  change (x.1 ∈ A ∧ S ∈ 𝓝[A] x.1) ↔ _
  rw [← map_nhds_subtypeVal x, mem_map]
  exact and_iff_right x.2

/-- Express the relative-interior closure literally as a closure in the
subtype. This applies even at singular points and on lower-dimensional real pieces. -/
theorem closure_ri_subtype (A S : Set X) :
    (Subtype.val : A → X) ⁻¹' (A ∩ closure (ri A S)) =
      closure (interior ((Subtype.val : A → X) ⁻¹' S)) := by
  rw [← ri_subtype]
  have hsub : ri A S ⊆ Set.range (Subtype.val : A → X) := by
    rw [Subtype.range_val]
    exact fun _ hx ↦ hx.1
  ext x
  rw [mem_preimage, mem_inter_iff, closure_subtype, image_preimage_eq_of_subset hsub]
  exact and_iff_right x.2

end Relative

section Restriction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem ri_preimage (hf : IsOpenEmbedding f) (A S : Set Y) :
    ri (f ⁻¹' A) (f ⁻¹' S) = f ⁻¹' ri A S := by
  ext x
  change (f x ∈ A ∧ f ⁻¹' S ∈ 𝓝[f ⁻¹' A] x) ↔ (f x ∈ A ∧ S ∈ 𝓝[A] f x)
  rw [← hf.map_nhdsWithin_preimage_eq A x, mem_map]

theorem closure_ri_preimage (hf : IsOpenEmbedding f) (A S : Set Y) :
    (f ⁻¹' A) ∩ closure (ri (f ⁻¹' A) (f ⁻¹' S)) = f ⁻¹' (A ∩ closure (ri A S)) := by
  rw [ri_preimage hf, preimage_inter, hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]

/-- A chart of the ambient space restricts to an open embedding on
any subset in the subspace topology. The empty source case is allowed. -/
theorem atlas_preimage {H : Type*} [TopologicalSpace H]
    (hf : IsOpenEmbedding f) {B : Set Y} (hatlas : Nonempty (ChartedSpace H B)) :
    Nonempty (ChartedSpace H (f ⁻¹' B)) := by
  obtain ⟨atlas⟩ := hatlas
  letI := atlas
  rcases isEmpty_or_nonempty (f ⁻¹' B) with hempty | hne
  · letI := hempty
    exact ⟨ChartedSpace.empty _ _⟩
  · letI := hne
    have hr : IsOpenEmbedding (B.restrictPreimage f) := hf.restrictPreimage B
    letI := hr.singletonChartedSpace
    exact ⟨ChartedSpace.comp H B _⟩

end Restriction

/-- The choice of the coordinate norm cannot evade the obstruction. A
chart over any model homeomorphic to the coordinate space gives a chart
over that coordinate space. -/
theorem atlas_change_model {H K M : Type*} [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] (e : H ≃ₜ K) (h : Nonempty (ChartedSpace H M)) :
    Nonempty (ChartedSpace K M) := by
  obtain ⟨chart⟩ := h
  letI := chart
  letI : ChartedSpace K H := e.symm.chartedSpace
  exact ⟨ChartedSpace.comp K H M⟩

theorem atlas_of_euclidean {M : Type*} [TopologicalSpace M] {n : ℕ}
    (h : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) :
    Nonempty (ChartedSpace (Fin n → ℝ) M) :=
  atlas_change_model (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph h

section AffineChart

variable {ι : Type} {Y : Type*} [TopologicalSpace Y] {j : Point ι → Y}
    {A B : Set Y} {P Q : Variety ι}

/-- The real parent boundary commutes with restriction to the affine chart. -/
theorem boundary_preimage (hj : IsOpenEmbedding j) (hP : j ⁻¹' A = realLocus P) (S : Set Y) :
    boundary P (j ⁻¹' S) = j ⁻¹' (S \ ri A S) := by
  rw [boundary, ← hP, ri_preimage hj, preimage_sdiff]

/-- The induced child region commutes with chart restriction using the
relative interior in the full child real locus. -/
theorem induced_preimage (hj : IsOpenEmbedding j) (hP : j ⁻¹' A = realLocus P)
    (hQ : j ⁻¹' B = realLocus Q) (S : Set Y) :
    induced P (j ⁻¹' S) Q = j ⁻¹' (B ∩ closure (ri B (B ∩ (S \ ri A S)))) := by
  rw [induced, boundary_preimage hj hP, ← hQ, ← preimage_inter]
  exact closure_ri_preimage hj B _

/-- The topological fields of `RegularRegion` restrict to every open
chart. The affine complex dimension and finite sign description remain
explicit inputs. -/
theorem regularRegion_preimage {n : ℕ} {S : Set Y}
    (hj : IsOpenEmbedding j) (hP : j ⁻¹' A = realLocus P)
    (hsub : S ⊆ A) (hclosed : IsClosed S) (hdense : A ∩ closure (ri A S) = S)
    (hatlas : Nonempty (ChartedSpace (Fin n → ℝ) (ri A S)))
    (hdim : dim P = n) (hsigns : FiniteSigns (j ⁻¹' S)) :
    RegularRegion P (j ⁻¹' S) n := by
  refine ⟨hdim, ?_, hsigns, hclosed.preimage hj.continuous, ?_, ?_⟩
  · rw [← hP]
    exact preimage_mono hsub
  · rw [← hP, closure_ri_preimage hj, hdense]
  · rw [← hP, ri_preimage hj]
    exact atlas_preimage hj hatlas

end AffineChart
end Boundary.Affine

namespace Boundary

open Boundary.Affine

/-- The obstruction in one open chart contradicts even a global topological
atlas on the relative interior. The identifications of the two real loci,
the rank equations, and reachability in the actual parent boundary are
inputs. This statement does not assume a sign description of the child. -/
theorem no_ambient_chart_of_rowEquations {Y : Type*} [TopologicalSpace Y] {j : Coord → Y}
    {A B S : Set Y} {P Q : Variety Idx} {p : Coord} {u v : Reach.Leaf}
    (hj : IsOpenEmbedding j) (hP : j ⁻¹' A = realLocus P) (hQ : j ⁻¹' B = realLocus Q)
    (hp : p ∈ realLocus Q) (hv : Transversal.Valid (bottomExt p) u v)
    (hr : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → rowEquations u v y)
    (hb : ∀ᶠ y in 𝓝 p, central y → j y ∈ S \ ri A S) :
    ¬ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 12))
      (ri B (B ∩ closure (ri B (B ∩ (S \ ri A S)))))) := by
  intro ha
  have hs := atlas_preimage hj (atlas_of_euclidean ha)
  rw [← ri_preimage hj, ← induced_preimage hj hP hQ, hQ] at hs
  have hb' : ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary P (j ⁻¹' S) := by
    simp_rw [boundary_preimage hj hP]
    exact hb
  exact not_chart_of_central_patch (by decide : 8 < 12) hp
    (eventually_central_of_rowEquations hv hr) hb' hs

end Boundary
