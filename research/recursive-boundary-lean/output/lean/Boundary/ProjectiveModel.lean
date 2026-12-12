import Boundary.ProjectiveTree
import Boundary.ProjectiveEmbedding

/-!
# From homogeneous tests on full frames to ordinary complex projective lines

Transport complex closure, irreducible components and global Krull dimension.
The topology on complex lines in this file is the homogeneous Zariski topology.
-/

noncomputable section

namespace Boundary.Projective

open Set MvPolynomial Topology Pivot Pivot.Plucker ProjectivePoint

local instance : TopologicalSpace (CLine Label) := zariski Label
attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {V W S : Set CFrame}

def model (V : Set CFrame) : Set (CLine Label) := Set.range (line (V := V))

theorem mem_model {x : CLine Label} :
    x ∈ model V ↔ ∃ A ∈ V, ∃ ha : Full A, framePoint A ha = x := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.repFrame,p.repFrame_spec.1,p.repFrame_spec.2.1,rfl⟩
  · rintro ⟨A,hA,ha,rfl⟩
    let p : ProjectivePoint V := ⟨homogeneousAt A,A,hA,ha,rfl⟩
    exact ⟨p,line_eq p ha rfl⟩

theorem model_mono (h : W ⊆ V) : model W ⊆ model V := by
  intro x hx
  obtain ⟨A,ha,hf,he⟩ := mem_model.mp hx
  exact mem_model.mpr ⟨A,h ha,hf,he⟩

theorem model_grass : model Plucker.grass.val = grass 4 := by
  ext x
  rw [mem_model]
  constructor
  · rintro ⟨A,_,ha,rfl⟩
    exact ⟨A,ha.delta_ne,rfl⟩
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact ⟨A,mem_univ _,⟨i,hi⟩,rfl⟩

def modelHomeomorph (V : Set CFrame) : ProjectivePoint V ≃ₜ model V :=
  (show IsEmbedding (line (V := V)) from ⟨line_inducing _,line_injective _⟩).toHomeomorph

theorem dimension_model (V : Set CFrame) :
    topologicalKrullDim (model V) = topologicalKrullDim (ProjectivePoint V) :=
  (IsHomeomorph.topologicalKrullDim_eq _ (modelHomeomorph V).isHomeomorph).symm

theorem model_closed (h : projClosure V = V) : IsClosed (model V) :=
  (line_closedEmbedding h).isClosed_range

theorem model_closure (hs : ∀ A ∈ S, Full A) :
    closure (model S) = model (projClosure S) := by
  refine Set.Subset.antisymm (closure_minimal (model_mono (subset_projClosure _))
    (model_closed (projClosure_idem _))) ?_
  intro x hx
  apply mem_closure_iff.mpr
  intro U hu hU
  obtain ⟨d,F,hf,hxF,hF⟩ := hu x hU
  have hv : ¬ Vanishes S F := fun h => hxF
    ((mem_line_range (projClosure_idem S) x).mp hx d F hf (h.closure hf))
  unfold Vanishes at hv
  push Not at hv
  obtain ⟨A,hA,ha⟩ := hv
  exact ⟨_,hF (show framePoint A (hs A hA) ∈ nonzeroSet F from
    fun h => ha ((framePoint_eval_zero hf A _).mp h)),
    mem_model.mpr ⟨A,hA,hs A hA,rfl⟩⟩

theorem component_image {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {A : Set α} (h : A ∈ irreducibleComponents α) :
    e '' A ∈ irreducibleComponents β := by
  refine ⟨h.1.image e e.continuous.continuousOn,?_⟩
  intro B hb hsub b hb'
  have hle : A ⊆ e.symm '' B := fun a ha =>
    ⟨e a,hsub ⟨a,ha,rfl⟩,e.symm_apply_apply a⟩
  exact ⟨e.symm b,h.2 (hb.image _ e.symm.continuous.continuousOn)
    hle ⟨b,hb',rfl⟩,e.apply_symm_apply b⟩

theorem model_component (h : points V W ∈ irreducibleComponents (ProjectivePoint V)) :
    (Subtype.val : model V → CLine Label) ⁻¹' model W ∈ irreducibleComponents (model V) := by
  have he : modelHomeomorph V '' points V W =
      (Subtype.val : model V → CLine Label) ⁻¹' model W := by
    ext x
    obtain ⟨p,rfl⟩ := (modelHomeomorph V).surjective x
    rw [(modelHomeomorph V).injective.mem_set_image,mem_preimage,mem_model]
    change p ∈ points V W ↔ ∃ A ∈ W, ∃ ha : Full A, framePoint A ha = p.line
    constructor
    · rintro ⟨A,hA,ha,he⟩
      exact ⟨A,hA,ha,(line_eq p ha he).symm⟩
    · rintro ⟨A,hA,ha,he⟩
      exact ⟨A,hA,ha,p.repFrame_spec.2.2.trans
        ((framePoint_eq_iff _ _).mp he.symm)⟩
  rw [← he]
  exact component_image _ h

end Boundary.Projective
