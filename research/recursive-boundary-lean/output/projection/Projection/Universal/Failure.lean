import Projection.Universal.Trace
import Projection.Normal.Failure

/-!
# Both obstructions on the same projective flag for every positive input

The fourth real interior has relatively open patches of dimensions
eight and twelve. Every point of the eight-dimensional patch has
a nonnormal complex local ring. Sources and two-sided approaches
are attached to the same flag.
-/

noncomputable section

namespace Boundary.Universal

open Set Topology Filter Projective Pivot Pivot.Plucker FourStep Boundary.Normal

attribute [local irreducible] Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

variable {Z : Data} {Y : Cone} {R : Set Plane}

theorem bad_patch (hz : Positive Z)
    (h : ABL.ChartTrace (headBlock Z) (headBlock_pos (n := 8) hz).ne' 12 Y R
      ((physicalWindow hz).face walls) (S₄ (physicalWindow hz) (region (normalized Z)))) :
    BadPatch (model Y.val) (Projective.embed '' R) := by
  let Q := (physicalWindow hz).face walls
  have hQ : Q.asIdeal = Affine.equations (Reach.fourthChart (normalized Z)) :=
    ((physicalWindow hz).face_equations walls).trans (congrArg Affine.equations (fourth_patch_eq hz))
  obtain ⟨p,hp,he⟩ := locus_patch hz
  obtain ⟨U,hU,hu,hm⟩ := eventually_nhds_iff.mp he
  have hcentral : ∀ y ∈ U, y ∈ Affine.realLocus Q ↔ central y := fun y hy => (hU y hy).1
  unfold BadPatch
  rw [real_model,inside_model]
  apply Throughout.embed embed_closed.toIsEmbedding
  apply Throughout.of_chart (graphPoint_isOpenEmbedding (headBlock Z) (headBlock_pos (n := 8) hz).ne')
  rw [h.points]
  refine ⟨U,hu,?_,liftEight ⁻¹' U,hu.preimage continuous_liftEight,
    ⟨bottomEight p,?_⟩,⟨eightPatchHomeomorph hcentral⟩⟩
  · rintro y ⟨hy,hyU⟩
    have hi := (hU y hyU).2.1.mpr ((hcentral _ hyU).mp hy)
    refine ⟨⟨_,show y ∈ graphPoint _ _ ⁻¹' ABL.inside (ABL.real Y) R by
      rw [h.interior];exact hi,rfl⟩,trace_failure h hQ ?_⟩
    refine certificate_of_generators hQ hy ?_ (hU y hyU).2.2
    rintro _ ⟨a,b,x,_,hf,rfl⟩
    exact fourLeafRows_normalized_sparse hz hf
  · change liftEight (bottomEight p) ∈ U
    rwa [liftEight_bottomEight hp]

theorem failure (hz : Positive Z) : Failure Z := by
  obtain ⟨f,_,h₄⟩ := ABL.traced_flag hz
  exact ⟨projectFlag hz f,bad_patch hz h₄⟩

theorem all_positive (Z : Mat 10 8 ℝ)
    (hp : ∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) :
    ∃ f : Projective.Flag Z,
      BadPatch f.X₄ f.S₄ ∧ ¬ Canonical.Normal f.X₄ ∧
      Patch (inside f.X₄ f.S₄) 8 ∧ Patch (inside f.X₄ f.S₄) 12 ∧
      (∀ d : ℕ, ¬ atlas d f.X₄ f.S₄) ∧
      (∀ x ∈ f.S₄, (∃ W : NonnegativePlane 4 10, mapPlane (Z := Z) (by decide) hp W = x) ∧
        x ∈ boundary f.X₃ f.S₃ ∧ x ∈ closure (inside f.X₃ f.S₃) ∧
        x ∈ closure (real f.X₃ \ f.S₃)) := by
  obtain ⟨f,hb⟩ := failure (Z := Z) hp
  exact ⟨f,hb,hb.not_normal,hb.eight,f.fourth.child.patch,f.impossible hb.eight,
    fun x hx => ⟨f.sources hp x hx,f.fourth.reached hx,f.fourth.approach hx⟩⟩

theorem all_fail (Z : Mat 10 8 ℝ)
    (hp : ∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) :
    ¬ AllNormal 16 (grass 4) (tree Z) ∧ ¬ Atlases 16 (grass 4) (tree Z) ∧
      ¬ Recursive 16 (grass 4) (tree Z) ∧
        ∀ normal : Bool, ¬ Canonical.PositiveGeometry normal 16 (grass 4) (tree Z) :=
  (failure (Z := Z) hp).both

end Boundary.Universal
