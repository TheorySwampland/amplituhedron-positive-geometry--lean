import Projection.Image
import Projection.Path

/-!
# The unconditional projective obstruction

Every positive matrix at this size admits the specified chain of four
actual components with a twelve-dimensional patch on the last one.
The additional eight-dimensional patch and the contradiction are asserted
on a nonempty open family of positive matrices.
-/

noncomputable section

namespace Boundary.ABL

open Set Filter Topology Boundary.Affine Pivot Pivot.Plucker FourStep

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

def HasFlag (Z : Data) : Prop :=
  ∃ X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄,
    Step 15 grass (tree Z) X₁ S₁ ∧
    Step 14 X₁ S₁ X₂ S₂ ∧ Step 13 X₂ S₂ X₃ S₃ ∧ Step 12 X₃ S₃ X₄ S₄ ∧
    Patch (inside (real X₄) S₄) 12

theorem flag_of_selection {Z : Data} {B : Mat 8 8 ℝ} {hB : B.det ≠ 0}
    {W : Window Idx} {R : Set Coord}
    (h₀ : ChartTrace B hB 16 grass (tree Z) (ambient Idx) R)
    (h : Orthant W walls R) (c : Selected W R) : HasFlag Z := by
  obtain ⟨X₁,c₁,h₁⟩ := h₀.descend c.one
  obtain ⟨X₂,c₂,h₂⟩ := h₁.descend c.two
  obtain ⟨X₃,c₃,h₃⟩ := h₂.descend c.three
  obtain ⟨X₄,c₄,h₄⟩ := h₃.descend c.four
  obtain ⟨_,U,hu,_,hU⟩ := h.with_closure.last_face_patch (real_traces h).four
    (Fintype.equivOfCardEq ((Fintype.card_fin 12).trans free_card.symm))
  refine ⟨X₁,_,X₂,_,X₃,_,X₄,_,⟨c₁,rfl⟩,⟨c₂,rfl⟩,⟨c₃,rfl⟩,⟨c₄,rfl⟩,?_⟩
  apply Patch.of_chart (graphPoint_isOpenEmbedding B hB)
  rw [h₄.interior]
  exact ⟨U,hu,hU⟩

theorem positive_flag {Z : Data} (hZ : Positive Z) : HasFlag Z :=
  flag_of_selection (init_trace hZ) (physical_orthant hZ) (Projection.actual_four hZ)

theorem four_of_data {Z : Data} (hZ : Positive Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) : FourCuts Z := by
  have hM := normalized_positive (n := 8) hZ
  have hi := headBlock_normalized (n := 8) hZ
  have hpair := two_patches hZ rfl ho hc hM hi
  have hb := boundary_of_trace hM hi hZ rfl ho
  have hreach := hb.self_of_nhds central_referencePoint
  have hp := referencePoint_mem_of_eventually (hc.mono fun _ h => closed_graph_mem hZ h)
  have hz := eventually_central_of_rowEquations ho.self_of_nhds.valid_referencePoint
    (rank_equations_near hZ ho.self_of_nhds)
  have href := mem_ri_induced_of_local_boundary hp
    ((hz.and hb).mono fun _ hy h => hy.2 (hy.1 h))
  exact path_of_selection (init_trace hZ) (Projection.actual_four hZ)
    hreach href hpair.2.1 hpair.2.2.1 hpair.2.2.2

theorem four_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ FourCuts Z :=
  eventually_bothData.mono fun _ h => ⟨h.1,four_of_data h.1 h.2.1 h.2.2⟩

theorem four_open_family :
    ∃ V : Set (Mat 10 8 ℝ), IsOpen V ∧ sample ∈ V ∧
      ∀ Z ∈ V, Positive Z ∧ FourCuts Z := by
  obtain ⟨V,hV,hopen,hs⟩ := eventually_nhds_iff.mp four_near
  exact ⟨V,hopen,hs,hV⟩

theorem four_in_every_open {U : Set (Mat 10 8 ℝ)} (hu : RealZariskiOpen U)
    (hne : U.Nonempty) : ∃ Z ∈ U, Positive Z ∧ FourCuts Z :=
  hu.meets hne four_near

end Boundary.ABL
