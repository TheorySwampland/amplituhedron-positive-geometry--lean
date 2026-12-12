import Projection.Four
import Boundary.NonNormal

/-!
# Both obstructions on the same actual chain

This supplement combines the local-ring computation with the manifold
failure. The latter was proved in Four without the normality convention.
-/

noncomputable section

namespace Boundary.ABL

open Set Filter Topology Boundary.Affine Pivot Pivot.Plucker FourStep Boundary.Normal

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

/-- The named open chart is a chart of this same Y. The local ring is the
localization of the complex affine coordinate ring at its real point. -/
def BadLocalRing (Y : Cone) (T : Set Plane) : Prop :=
  ∃ (B : Mat 8 8 ℝ) (hB : B.det ≠ 0) (P : Variety Idx) (D : Set Coord),
    ChartTrace B hB 12 Y T P D ∧
    graphPoint B hB referencePoint ∈ inside (real Y) T ∧
    NonNormalAt P referencePoint

def JointFailure (Z : Data) : Prop :=
  ∃ X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄,
    Step 15 grass (tree Z) X₁ S₁ ∧
    Step 14 X₁ S₁ X₂ S₂ ∧ Step 13 X₂ S₂ X₃ S₃ ∧ Step 12 X₃ S₃ X₄ S₄ ∧
    Obstruction X₃ S₃ X₄ S₄ ∧ BadLocalRing X₄ S₄

theorem joint_of_selection {Z : Data} {B : Mat 8 8 ℝ} {hB : B.det ≠ 0}
    {W : Window Idx} {R : Set Coord}
    (h₀ : ChartTrace B hB 16 grass (tree Z) (ambient Idx) R)
    (c : Selected W R)
    (hb : referencePoint ∈ Affine.boundary (W.face third) (S₃ W R))
    (hp : referencePoint ∈ ri (realLocus (W.face walls)) (S₄ W R))
    (he : HasPatch (ri (realLocus (W.face walls)) (S₄ W R)) 8)
    (ht : HasPatch (ri (realLocus (W.face walls)) (S₄ W R)) 12)
    (hn : ¬ Nonempty (ChartedSpace (Fin 12 → ℝ)
      (ri (realLocus (W.face walls)) (S₄ W R))))
    (hl : NonNormalAt (W.face walls) referencePoint) : JointFailure Z := by
  obtain ⟨X₁,c₁,h₁⟩ := h₀.descend c.one
  obtain ⟨X₂,c₂,h₂⟩ := h₁.descend c.two
  obtain ⟨X₃,c₃,h₃⟩ := h₂.descend c.three
  obtain ⟨X₄,c₄,h₄⟩ := h₃.descend c.four
  refine ⟨X₁,_,X₂,_,X₃,_,X₄,_,⟨c₁,rfl⟩,⟨c₂,rfl⟩,⟨c₃,rfl⟩,⟨c₄,rfl⟩,
    obstruction_of_charts (W := W) (R := R) ⟨_,_,rfl⟩ h₃ h₄ hb hp he ht hn,
    B,hB,_,_,h₄,?_,hl⟩
  exact (congrArg (fun A : Set Coord => referencePoint ∈ A) h₄.interior).mpr hp

theorem joint_of_data {Z : Data} (hZ : Positive Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) : JointFailure Z := by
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
  exact joint_of_selection (init_trace hZ) (Projection.actual_four hZ)
    hreach href hpair.2.1 hpair.2.2.1 hpair.2.2.2
    (fourth_non_normal hZ ho.self_of_nhds hc)

theorem joint_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ JointFailure Z :=
  eventually_bothData.mono fun _ h => ⟨h.1,joint_of_data h.1 h.2.1 h.2.2⟩

theorem joint_in_every_open {U : Set Data} (hu : RealZariskiOpen U)
    (hn : U.Nonempty) : ∃ Z ∈ U, Positive Z ∧ JointFailure Z :=
  hu.meets hn joint_near

end Boundary.ABL
