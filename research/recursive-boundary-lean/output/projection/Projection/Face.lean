import Projection.Recursion
import Projection.TreeSigns
import Projection.Patch
import Projection.Flag

/-!
# The actual projective starting pair and its assigned faces

All properties below are stated in the projective spaces used for the
canonical-form recursion. A patch specifies a relatively open subset of
the *entire* real interior in the assigned component.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology Canonical Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv Positive
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι]
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

structure Face (n : ℕ) (X : Set (CLine ι)) (S : Set (RLine ι)) : Prop where
  data : Geometry false n X S
  generated : closure (inclusion '' inside X S) = X
  patch : Patch (inside X S) n

structure Step (n : ℕ) (X : Set (CLine ι)) (S : Set (RLine ι))
    (Y : Set (CLine ι)) (T : Set (RLine ι)) : Prop where
  component : divisor X S Y n
  assigned : T = piece X S Y
  proper : Y ⊂ X
  strict : T ⊂ S
  reached : T ⊆ boundary X S
  approach : T ⊆ closure (inside X S) ∩ closure (real X \ S)
  child : Face n Y T

variable {n : ℕ}

theorem Face.descend {X Y : Set (CLine ι)} {S T : Set (RLine ι)}
    (h : Face (n+1) X S) (hd : divisor X S Y n)
    (he : T = piece X S Y) (hp : Patch (inside Y T) n) : Step n X S Y T := by
  subst T
  exact ⟨hd,rfl,hd.proper h.data,piece_proper _ h.data,
    piece_subset h.data.closed h.data.subset h.data.dense,piece_approach _ h.data,
    hd.inherit h.data,hd.generated h.data,hp⟩

omit [Fintype ι] in
theorem Step.propagate {X Y : Set (CLine ι)} {S T : Set (RLine ι)}
    (h : Step n X S Y T) (ha : Atlases (n+1) X S) : Atlases n Y T :=
  h.assigned.symm ▸ ha.2 Y h.component

variable {X Y : Cone} {S T : Set Plane} {Z : Data}

theorem model_irreducible (X : Cone) : IsIrreducible (model X.val) := by
  have he : ProjectivePoint.points X.val X.val = univ :=
    eq_univ_of_forall fun p => p.represented
  have hi := ProjectivePoint.irreducible_points X Subset.rfl
  rw [he] at hi
  rw [model,← image_univ]
  exact hi.image _ (ProjectivePoint.line_inducing _).continuous.continuousOn

theorem generated_model (h : ABL.generatedByInterior X S) :
    closure (inclusion '' inside (model X.val) (embed '' S)) = model X.val := by
  rw [inside_model,inclusion_model,model_closure (fun _ hv => full_of_mem_allFrames hv)]
  unfold ABL.generatedByInterior ambientFrames at h
  simp only [Matrix.mul_one] at h
  exact congrArg model h

theorem patch_model (h : ABL.Patch (ABL.inside (ABL.real X) S) n) :
    Patch (inside (model X.val) (embed '' S)) n := by
  rw [inside_model]
  exact Patch.image h embed_closed.toIsEmbedding

theorem assigned_model (h : Face (n+1) (model X.val) (embed '' S))
    (ha : ABL.Assigned n X S Y T) :
    Step n (model X.val) (embed '' S) (model Y.val) (embed '' T) :=
  h.descend (divisor_model ha.component) (by rw [piece_model,← ha.part])
    (patch_model ha.shape.patch)

theorem tree_face (hz : Positive Z) : Face 16 (grass 4) (tree Z) ∧ Region 16 (grass 4) (tree Z) := by
  have h := ABL.tree_region hz
  have hf := ABL.tree_real_face hz
  have he := generated_model hf.generated
  have hs := tree_signs Z
  rw [tree_model hz] at hs
  rw [← model_grass,tree_model hz]
  have hg : Geometry false 16 (model Plucker.grass.val) (embed '' ABL.tree Z) := by
    refine ⟨?_,model_irreducible _,?_,h.nonempty.image _,?_,
      embed_closed.isClosedMap _ h.closed,hs,?_,by simp⟩
    · exact he ▸ closure_defined _
    · rw [dimension_model,h.dimension]
    · rw [real_model]
      exact image_mono h.subset
    · rw [regularize_model,h.closure_interior]
  exact ⟨⟨hg,he,patch_model hf.patch⟩,(region_iff hg).mpr (atlas_model.mpr h.atlas)⟩

theorem initial_range (hz : Positive Z) : Region 16 (grass 4)
    (Set.range (mapPlane (Z := Z) (by decide) hz)) := by
  rw [← tree_range]
  exact (tree_face hz).2

theorem tree_recursion_iff (hz : Positive Z) :
    Recursive 16 (grass 4) (tree Z) ↔ Atlases 16 (grass 4) (tree Z) :=
  recursive_iff (tree_face hz).1.data

end Boundary.Projective
