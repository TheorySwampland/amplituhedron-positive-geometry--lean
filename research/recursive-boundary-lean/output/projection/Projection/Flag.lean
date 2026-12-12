import Projection.Assigned
import Projection.Minimal

/-!
# Four real assignments with finite signs and the expected patches

Keep the data in the original Grassmannian. Both traces at the end of the
chain are retained, so the dimension obstruction is attached to this very
choice of projective divisors.
-/

noncomputable section

namespace Boundary.ABL

open Set Topology Filter Boundary.Affine Pivot Pivot.Plucker FourStep

attribute [local irreducible] Matrix.det Matrix.inv Positive normalized
set_option maxRecDepth 4096

structure FullFlag (Z : Data) where
  X₁ : Cone
  S₁ : Set Plane
  X₂ : Cone
  S₂ : Set Plane
  X₃ : Cone
  S₃ : Set Plane
  X₄ : Cone
  S₄ : Set Plane
  start : Region 16 grass (tree Z)
  initial : RealFace 16 grass (tree Z)
  first : Assigned 15 grass (tree Z) X₁ S₁
  second : Assigned 14 X₁ S₁ X₂ S₂
  third : Assigned 13 X₂ S₂ X₃ S₃
  fourth : Assigned 12 X₃ S₃ X₄ S₄

variable {Z : Data}

theorem FullFlag.in_tree (f : FullFlag Z) : f.S₄ ⊆ tree Z :=
  f.fourth.proper.1.trans (f.third.proper.1.trans (f.second.proper.1.trans f.first.proper.1))

theorem FullFlag.last_region (f : FullFlag Z) (h : Recursive 16 grass (tree Z)) :
    Region 12 f.X₄ f.S₄ :=
  (f.fourth.propagate (f.third.propagate (f.second.propagate (f.first.propagate h)))).1

theorem FullFlag.fails (f : FullFlag Z) (h : Obstruction f.X₃ f.S₃ f.X₄ f.S₄) :
    ¬ Region 12 f.X₄ f.S₄ ∧ ¬ Recursive 16 grass (tree Z) := by
  have hf : ¬ Region 12 f.X₄ f.S₄ := fun r => h.no_atlas r.atlas
  exact ⟨hf,fun r => hf (f.last_region r)⟩

theorem full_flag_of_chain {B : Mat 8 8 ℝ} {hB : B.det ≠ 0}
    {W : Window Idx} {R : Set Coord} (hz : Positive Z)
    (h₀ : ChartTrace B hB 16 grass (tree Z) (ambient Idx) R)
    (ho : Orthant W walls R) (c : Chain W R) :
    ∃ f : FullFlag Z,
      ChartTrace B hB 13 f.X₃ f.S₃ (W.face third) (S₃ W R) ∧
      ChartTrace B hB 12 f.X₄ f.S₄ (W.face walls) (S₄ W R) := by
  obtain ⟨X₁,c₁,h₁⟩ := h₀.assign (tree_stable hz) ho c.firstComponent c.firstPatch
  obtain ⟨X₂,c₂,h₂⟩ := h₁.assign c₁.stable ho c.secondComponent c.secondPatch
  obtain ⟨X₃,c₃,h₃⟩ := h₂.assign c₂.stable ho c.thirdComponent c.thirdPatch
  obtain ⟨X₄,c₄,h₄⟩ := h₃.assign c₃.stable ho c.fourthComponent c.fourthPatch
  exact ⟨⟨X₁,_,X₂,_,X₃,_,X₄,_,tree_region hz,tree_real_face hz,c₁,c₂,c₃,c₄⟩,h₃,h₄⟩

theorem traced_flag (hz : Positive Z) :
    ∃ f : FullFlag Z,
      ChartTrace (headBlock Z) (headBlock_pos (n := 8) hz).ne' 13 f.X₃ f.S₃
        ((physicalWindow hz).face third) (S₃ (physicalWindow hz) (region (normalized Z))) ∧
      ChartTrace (headBlock Z) (headBlock_pos (n := 8) hz).ne' 12 f.X₄ f.S₄
        ((physicalWindow hz).face walls) (S₄ (physicalWindow hz) (region (normalized Z))) :=
  full_flag_of_chain hz (init_trace hz) (physical_orthant hz) (Projection.actual_chain hz)

theorem full_flag (hz : Positive Z) : Nonempty (FullFlag Z) :=
  ⟨(traced_flag hz).choose⟩

def FlagFailure (Z : Data) : Prop :=
  ∃ f : FullFlag Z, Obstruction f.X₃ f.S₃ f.X₄ f.S₄

theorem FlagFailure.four (h : FlagFailure Z) : FourCuts Z := by
  obtain ⟨f,ho⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,f.first.toStep,f.second.toStep,f.third.toStep,f.fourth.toStep,ho⟩

theorem flag_failure_of_data (hZ : Positive Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) : FlagFailure Z := by
  obtain ⟨f,h₃,h₄⟩ := traced_flag hZ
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
  exact ⟨f,obstruction_of_charts (W := physicalWindow hZ) (R := region (normalized Z))
    ⟨_,_,f.third.part⟩ h₃ h₄ hreach href hpair.2.1 hpair.2.2.1 hpair.2.2.2⟩

theorem flags_near : ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ FlagFailure Z :=
  eventually_bothData.mono fun _ h => ⟨h.1,flag_failure_of_data h.1 h.2.1 h.2.2⟩

theorem flags_open_family :
    ∃ V : Set (Mat 10 8 ℝ), IsOpen V ∧ sample ∈ V ∧
      ∀ Z ∈ V, Positive Z ∧ FlagFailure Z := by
  obtain ⟨V,hV,hopen,hs⟩ := eventually_nhds_iff.mp flags_near
  exact ⟨V,hopen,hs,hV⟩

theorem flags_in_every_open {U : Set (Mat 10 8 ℝ)} (hu : RealZariskiOpen U)
    (hn : U.Nonempty) : ∃ Z ∈ U, Positive Z ∧ FlagFailure Z :=
  hu.meets hn flags_near

/-- Restrict the atlas requirement to chains carrying all the real evidence
listed above. The conclusion still fails. -/
theorem no_open_for_flags :
    ¬ ∃ U : Set (Mat 10 8 ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
      ∀ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) →
        ∀ f : FullFlag Z, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 12))
          (inside (real f.X₄) f.S₄)) := by
  rintro ⟨U,hu,hn,h⟩
  obtain ⟨Z,hz,hp,f,ho⟩ := flags_in_every_open hu hn
  unfold Positive at hp
  exact ho.no_atlas (h Z hz hp f)

end Boundary.ABL
