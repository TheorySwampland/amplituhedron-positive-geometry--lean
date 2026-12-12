import Projection.Lift
import Boundary.Selection
import Boundary.ActualTrace

/-!
# Four consecutive A.1 boundary pairs in the original coordinates

There is no child selector chosen by hand in the conclusion. Each step
specifies a component of the complex closure of the actual real boundary
of the preceding pair and the exact real regularization on that component.
-/

noncomputable section

namespace Boundary.ABL

open Set Filter Topology Boundary.Affine Pivot Pivot.Plucker FourStep

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

/-- One actual component, with its real region and global complex dimension. -/
structure Step (n : ℕ) (X : Cone) (S : Set Plane) (Y : Cone) (T : Set Plane) : Prop where
  component : child X S Y n
  part : T = boundaryPiece X S Y

/-- A nonempty open subset of the indicated real dimension. -/
def Patch (S : Set Plane) (n : ℕ) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧
    Nonempty ((S ∩ U : Set Plane) ≃ₜ V)

theorem Patch.of_chart {S : Set Plane} {n : ℕ} {f : Coord → Plane} (hf : IsOpenEmbedding f)
    (hp : HasPatch (f ⁻¹' S) n) : Patch S n := by
  obtain ⟨U,hU,V,hV,hne,⟨e⟩⟩ := hp
  have h := (hf.toIsEmbedding.homeomorphImage (f ⁻¹' S ∩ U)).trans
    (Homeomorph.setCongr (Set.image_preimage_inter f U S))
  exact ⟨f '' U,hf.isOpenMap _ hU,V,hV,hne,⟨h.symm.trans e⟩⟩

/-- The third real boundary and the fourth full real interior have a
point in common. Both dimensions occur on open parts of this same interior. -/
structure Obstruction (X : Cone) (S : Set Plane) (Y : Cone) (T : Set Plane) : Prop where
  reached : ∃ p ∈ boundarySet X S, p ∈ inside (real Y) T ∧
    p ∈ closure (inside (real X) S) ∧ p ∈ closure (real X \ S)
  eight : Patch (inside (real Y) T) 8
  twelve : Patch (inside (real Y) T) 12
  no_atlas : ¬ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 12)) (inside (real Y) T))

/-- All pairs and operations are in the original Grassmannian. -/
def FourCuts (Z : Data) : Prop :=
  ∃ X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄,
    Step 15 grass (tree Z) X₁ S₁ ∧
    Step 14 X₁ S₁ X₂ S₂ ∧ Step 13 X₂ S₂ X₃ S₃ ∧ Step 12 X₃ S₃ X₄ S₄ ∧
    Obstruction X₃ S₃ X₄ S₄

theorem Step.propagate {n : ℕ} {X Y : Cone} {S T : Set Plane}
    (hs : Step n X S Y T) (h : Recursive (n+1) X S) : Recursive n Y T := by
  rw [hs.part]
  exact h.2 _ hs.component

theorem FourCuts.fails {Z : Data} (h : FourCuts Z) : ¬ Recursive 16 grass (tree Z) := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,ho⟩ := h
  intro g
  have h12 := h₄.propagate (h₃.propagate (h₂.propagate (h₁.propagate g)))
  exact ho.no_atlas h12.1.atlas

variable {B : Mat 8 8 ℝ} {hB : B.det ≠ 0} {W : Window Idx}
  {X Y : Cone} {S T : Set Plane} {R : Set Coord}

theorem regularize_dense (A D : Set Plane) :
    regularize A D ⊆ closure (inside A (regularize A D)) := by
  rw [regularize_eq,inside_eq]
  apply Set.Subset.trans inter_subset_right
  apply closure_mono
  rintro x ⟨hx,hi⟩
  refine ⟨hx,?_⟩
  have hn : ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ D := eventually_nhdsWithin_iff.mp hi
  change ∀ᶠ y in 𝓝[A] x, y ∈ A ∩ closure (ri A D)
  exact eventually_nhdsWithin_iff.mpr (hn.eventually_nhds.mono fun _ hy ha =>
    ⟨ha,subset_closure ⟨ha,eventually_nhdsWithin_iff.mpr hy⟩⟩)

theorem boundary_approaches {p : Plane} (hreg : ∃ V U, S = boundaryPiece V U X)
    (hp : p ∈ boundarySet X S) :
    p ∈ closure (inside (real X) S) ∧ p ∈ closure (real X \ S) := by
  have hA : p ∈ real X := by
    obtain ⟨V,U,rfl⟩ := hreg
    have h := hp.1
    rw [boundaryPiece,regularize_eq] at h
    exact h.1
  constructor
  · obtain ⟨V,U,rfl⟩ := hreg
    exact regularize_dense _ _ hp.1
  · apply mem_closure_iff_frequently.mpr
    intro h
    apply hp.2
    rw [inside_eq]
    exact ⟨hA,eventually_nhdsWithin_iff.mpr (h.mono fun _ hy ha =>
      Classical.byContradiction fun hs => hy ⟨ha,hs⟩)⟩

theorem obstruction_of_charts
    (hreg : ∃ V U, S = boundaryPiece V U X)
    (h₃ : ChartTrace B hB 13 X S (W.face third) (S₃ W R))
    (h₄ : ChartTrace B hB 12 Y T (W.face walls) (S₄ W R))
    (hb : referencePoint ∈ Affine.boundary (W.face third) (S₃ W R))
    (hp : referencePoint ∈ ri (realLocus (W.face walls)) (S₄ W R))
    (he : HasPatch (ri (realLocus (W.face walls)) (S₄ W R)) 8)
    (ht : HasPatch (ri (realLocus (W.face walls)) (S₄ W R)) 12)
    (hn : ¬ Nonempty (ChartedSpace (Fin 12 → ℝ)
      (ri (realLocus (W.face walls)) (S₄ W R)))) : Obstruction X S Y T := by
  have hj := graphPoint_isOpenEmbedding B hB
  rw [← h₃.boundary] at hb
  rw [← h₄.interior] at hp he ht hn
  exact ⟨⟨graphPoint B hB referencePoint,hb,hp,boundary_approaches hreg hb⟩,
    Patch.of_chart hj he,Patch.of_chart hj ht,fun ha => hn (atlas_preimage hj (atlas_of_euclidean ha))⟩

theorem path_of_selection {Z : Data}
    (h₀ : ChartTrace B hB 16 grass (tree Z) (ambient Idx) R)
    (c : Selected W R)
    (hb : referencePoint ∈ Affine.boundary (W.face third) (S₃ W R))
    (hp : referencePoint ∈ ri (realLocus (W.face walls)) (S₄ W R))
    (he : HasPatch (ri (realLocus (W.face walls)) (S₄ W R)) 8)
    (ht : HasPatch (ri (realLocus (W.face walls)) (S₄ W R)) 12)
    (hn : ¬ Nonempty (ChartedSpace (Fin 12 → ℝ)
      (ri (realLocus (W.face walls)) (S₄ W R)))) : FourCuts Z := by
  obtain ⟨X₁,c₁,h₁⟩ := h₀.descend c.one
  obtain ⟨X₂,c₂,h₂⟩ := h₁.descend c.two
  obtain ⟨X₃,c₃,h₃⟩ := h₂.descend c.three
  obtain ⟨X₄,c₄,h₄⟩ := h₃.descend c.four
  exact ⟨X₁,_,X₂,_,X₃,_,X₄,_,⟨c₁,rfl⟩,⟨c₂,rfl⟩,⟨c₃,rfl⟩,⟨c₄,rfl⟩,
    obstruction_of_charts (W := W) (R := R) ⟨_,_,rfl⟩ h₃ h₄ hb hp he ht hn⟩

end Boundary.ABL
