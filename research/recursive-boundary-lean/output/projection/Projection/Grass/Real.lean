import Projection.Grass.Ring
import Projection.Patch

/-!
# The ordinary real atlas and its restriction to every relative interior

Real projective space and subspaces have their given topologies. The
inverse chart on a nonzero pivot consists of projective coordinate ratios.
-/

noncomputable section

namespace Boundary.Projective.Chart

open Set Topology Projectivization

attribute [local irreducible] Matrix.det Matrix.inv

variable {k : ℕ} (e : Positions k)

theorem coords_continuous :
    ContinuousOn (coords (K := ℝ) e) (affineOpen (pivot e)) := by
  apply (isQuotientMap_mk'.continuousOn_isOpen_iff (isOpen_affineOpen _)).mpr
  intro v hv
  apply ContinuousAt.continuousWithinAt
  have he : coords e ∘ mk' ℝ = fun w : {v : Labels k → ℝ // v ≠ 0} =>
      fun i => w.val (entry e i) / w.val (pivot e) := by
    funext w i
    rw [Function.comp_apply,mk'_eq_mk,coords,Canonical.affine_mk]
  rw [he]
  have h (j : Labels k) : Continuous fun w : {v : Labels k → ℝ // v ≠ 0} => w.val j :=
    (continuous_apply j).comp continuous_subtypeVal
  have hn : v.val (pivot e) ≠ 0 := (mk_mem_affineOpen_iff _ _ _).mp hv
  exact continuousAt_pi.mpr fun i => (h _).continuousAt.div₀ (h _).continuousAt hn

theorem real_embedding (hk : 1 ≤ k) : IsOpenEmbedding (chart e (real_grass_eq hk)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (chart_injective _ _) ?_
  · have hc : Continuous (fun x : Index k → ℝ => minors (frame e x)) := by
      apply continuous_pi
      intro i
      exact (show (fun x => minors (frame e x) i) = (fun x => MvPolynomial.eval x (polynomial e ℝ i))
        from funext fun x => (eval_polynomial _ _ _).symm) ▸ MvPolynomial.continuous_eval _
    have he : Continuous (param (K := ℝ) e) := continuous_mk hc (frame_nonzero e)
    exact he.subtype_mk _
  · intro U hu
    rw [image_chart]
    exact ((coords_continuous e).isOpen_inter_preimage
      (isOpen_affineOpen _) hu).preimage continuous_subtypeVal

theorem real_charts (hk : 1 ≤ k) :
    Nonempty (ChartedSpace (Index k → ℝ) (real (grass k))) := by
  have hc : ∀ p : real (grass k),
      ∃ g : OpenPartialHomeomorph (real (grass k)) (Index k → ℝ), p ∈ g.source := by
    intro p
    obtain ⟨e,he⟩ := chart_cover (real_grass_eq hk) p
    refine ⟨((real_embedding e hk).toOpenPartialHomeomorph _).symm,?_⟩
    change p ∈ ((real_embedding e hk).toOpenPartialHomeomorph _).target
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  choose g hg using hc
  exact ⟨⟨Set.range g,g,hg,fun p => ⟨p,rfl⟩⟩⟩

def euclidean (k : ℕ) : (Index k → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (4*k)) :=
  let e : Index k ≃ Fin (4*k) := Fintype.equivOfCardEq (by simp [Index,Nat.mul_comm])
  (Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).trans
    (EuclideanSpace.equiv _ ℝ).toHomeomorph.symm

theorem atlas_inside (hk : 1 ≤ k) (S : Set (RLine (Labels k))) :
    atlas (4*k) (grass k) S := by
  obtain ⟨h⟩ := Affine.atlas_change_model (euclidean k) (real_charts hk)
  let U := interior ((Subtype.val : real (grass k) → _) ⁻¹' S)
  have ho : IsOpen U := isOpen_interior
  have he : U ≃ₜ inside (grass k) S := IsEmbedding.subtypeVal.homeomorphImage U
  have hu : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (4*k))) U) := by
    rcases isEmpty_or_nonempty U with hU|hU
    · exact ⟨ChartedSpace.empty _ _⟩
    · let _ := ho.isOpenEmbedding_subtypeVal.singletonChartedSpace
      exact ⟨ChartedSpace.comp _ (real (grass k)) _⟩
  obtain ⟨a⟩ := hu
  exact ⟨he.chartedSpace⟩

end Boundary.Projective.Chart
