import Projection.RealVariety

/-!
# A.1 selects finitely many divisors defined over the reals

An irreducible component of the closure of a set in a Noetherian space
contains a relatively open subset of the closure. Consequently its trace
on the generating set is dense. Apply this to the actual real boundary.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology TopologicalSpace

variable {α : Type} [TopologicalSpace α] {D Y : Set α}

theorem component_facts (hy : Y ⊆ closure D)
    (h : (Subtype.val : closure D → α) ⁻¹' Y ∈ irreducibleComponents (closure D)) :
    IsClosed Y ∧ IsIrreducible Y := by
  have he : (Subtype.val : closure D → α) '' (Subtype.val ⁻¹' Y) = Y :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  exact ⟨he ▸ isClosed_closure.isClosedMap_subtypeVal _ (isClosed_of_mem_irreducibleComponents _ h),
    he ▸ h.1.image _ continuous_subtypeVal.continuousOn⟩

theorem component_density [NoetherianSpace α] (hy : Y ⊆ closure D)
    (h : (Subtype.val : closure D → α) ⁻¹' Y ∈ irreducibleComponents (closure D)) :
    closure (Y ∩ D) = Y := by
  obtain ⟨hc,hi⟩ := component_facts hy h
  obtain ⟨o,ho,⟨x,hx⟩,hs⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ h
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp ho
  refine Subset.antisymm (closure_minimal inter_subset_left hc) ?_
  apply (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2 hU ⟨x.val,hs hx,hx⟩).trans
  apply closure_minimal _ isClosed_closure
  have hle : U ∩ D ⊆ Y ∩ D :=
    fun y h => ⟨hs (show (⟨y,subset_closure h.2⟩ : closure D) ∈ _ from h.1),h.2⟩
  exact fun _ ha => closure_mono hle (hU.inter_closure ⟨ha.2,hy ha.1⟩)

variable {ι : Type}
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

section

variable {X C : Set (CLine ι)} {S : Set (RLine ι)} {n : ℕ}

theorem divisor.closed (h : divisor X S C n) : IsClosed C :=
  (component_facts h.1 h.2.1).1

theorem divisor.irreducible (h : divisor X S C n) : IsIrreducible C :=
  (component_facts h.1 h.2.1).2

theorem divisor.trace [Finite ι] (h : divisor X S C n) :
    closure (inclusion '' (real C ∩ boundary X S)) = C := by
  let _ : NoetherianSpace (CLine ι) := noetherian
  rw [real,image_preimage_inter]
  exact component_density h.1 h.2.1

theorem divisor.equations [Finite ι] (h : divisor X S C n) : definedOverReal C :=
  h.trace ▸ closure_defined _

theorem finite_divisors [Finite ι] (X : Set (CLine ι)) (S : Set (RLine ι)) (n : ℕ) :
    {C | divisor X S C n}.Finite := by
  refine ((finite_components (algebraic X S)).image
    (fun t => (Subtype.val : algebraic X S → CLine ι) '' t)).subset ?_
  intro C h
  exact ⟨_,h.2.1,image_preimage_eq_of_subset (by rw [Subtype.range_val];exact h.1)⟩

end

end Boundary.Projective
