import Boundary.LocalDimension
import Boundary.Localization

/-!
# The dimension of an open patch is determined by its topology

Use both directions of the dimension bound from Borsuk–Ulam. No hypothesis
of connectedness or a common ambient manifold is needed.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology

variable {α β : Type} [TopologicalSpace α] [TopologicalSpace β] {m n : ℕ}

def Patch (S : Set α) (n : ℕ) : Prop :=
  ∃ U : Set α, IsOpen U ∧ ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧
    Nonempty ((S ∩ U : Set α) ≃ₜ V)

theorem Patch.image {S : Set α} (h : Patch S n) {f : α → β} (hf : IsEmbedding f) :
    Patch (f '' S) n := by
  obtain ⟨U,hU,V,hV,hne,⟨e⟩⟩ := h
  obtain ⟨W,hW,rfl⟩ := hf.isInducing.isOpen_iff.mp hU
  let g := (hf.homeomorphImage (S ∩ f ⁻¹' W)).trans
    (Homeomorph.setCongr (image_inter_preimage f S W))
  exact ⟨W,hW,V,hV,hne,⟨g.symm.trans e⟩⟩

theorem chart_dimensions [Nonempty α] [ChartedSpace (Fin m → ℝ) α]
    [ChartedSpace (Fin n → ℝ) α] : m = n := by
  obtain ⟨x⟩ := ‹Nonempty α›
  let e := chartAt (Fin m → ℝ) x
  let f := chartAt (Fin n → ℝ) x
  have he : x ∈ e.source := mem_chart_source _ _
  have hf : x ∈ f.source := mem_chart_source _ _
  let t := e.symm.trans f
  have ht : t.source.Nonempty :=
    ⟨e x,e.map_source he,show e.symm (e x) ∈ f.source by rw [e.left_inv he];exact hf⟩
  have hv : t.target.Nonempty := ⟨_,t.map_source ht.choose_spec⟩
  exact le_antisymm
    (le_of_not_gt fun h => no_injection_of_lt h _ t.open_source ht _ t.continuousOn t.injOn)
    (le_of_not_gt fun h => no_injection_of_lt h _ t.open_target hv _ t.symm.continuousOn t.symm.injOn)

theorem Patch.dimension {S : Set α} (h : Patch S m)
    (ha : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) S)) : m = n := by
  obtain ⟨U,hU,V,hV,⟨y,hy⟩,⟨e⟩⟩ := h
  let T := S ∩ U
  let _ : Nonempty T := ⟨e.symm ⟨y,hy⟩⟩
  have hi : IsOpenEmbedding (Set.inclusion (show T ⊆ S from inter_subset_left)) := by
    refine ⟨IsEmbedding.inclusion _,?_⟩
    rw [Set.range_inclusion]
    have heq : (Subtype.val : S → α) ⁻¹' T = Subtype.val ⁻¹' U := by
      ext x
      exact and_iff_right x.property
    change IsOpen ((Subtype.val : S → α) ⁻¹' T)
    rw [heq]
    exact hU.preimage continuous_subtypeVal
  obtain ⟨atlas⟩ := Affine.atlas_of_euclidean ha
  let _ := hi.singletonChartedSpace
  let _ := ChartedSpace.comp (Fin n → ℝ) S T
  let _ := (hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).singletonChartedSpace
  exact chart_dimensions (α := T)

theorem Patch.incompatible {S : Set α} (h : Patch S m) (k : Patch S n) (hmn : m ≠ n) :
    ∀ d : ℕ, ¬ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) S) :=
  fun _ ha => hmn ((h.dimension ha).trans (k.dimension ha).symm)

end Boundary.Projective
