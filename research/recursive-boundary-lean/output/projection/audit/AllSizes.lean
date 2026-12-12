import Projection.AllSizes

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

namespace Audit

open Set Boundary.Projective

variable {ι : Type} (X : Set (CLine ι)) (S : Set (RLine ι))

theorem zariski_closure :
    algebraic X S = @closure (CLine ι) (zariski ι) (inclusion '' boundary X S) := rfl

theorem real_interior : inside X S =
    (Subtype.val : real X → RLine ι) '' interior ((Subtype.val : real X → RLine ι) ⁻¹' S) := rfl

local instance : TopologicalSpace (CLine ι) := zariski ι

theorem divisor_eq (Y : Set (CLine ι)) (n : ℕ) :
    divisor X S Y n ↔ Y ⊆ algebraic X S ∧
      (Subtype.val : algebraic X S → CLine ι) ⁻¹' Y ∈ irreducibleComponents (algebraic X S) ∧
      topologicalKrullDim Y = n := Iff.rfl

theorem zero : Recursive 0 X S ↔ Region 0 X S ∧ X.Subsingleton ∧ S = real X := Iff.rfl

theorem successor (n : ℕ) : Recursive (n+1) X S ↔ Region (n+1) X S ∧
    ∀ Y, divisor X S Y n → Recursive n Y (piece X S Y) := Iff.rfl

theorem atlas_successor (n : ℕ) : Atlases (n+1) X S ↔ atlas (n+1) X S ∧
    ∀ Y, divisor X S Y n → Atlases n Y (piece X S Y) := Iff.rfl

end Audit

#print Boundary.Mat
#print Boundary.entries
#print Boundary.RealZariskiOpen
#print Boundary.Positive
#print Boundary.GenericPositive
#print Boundary.EverySize
#print Boundary.Nonnegative
#print Boundary.spanRows
#print Boundary.NonnegativePlane
#print Boundary.Affine.HomogeneousUnion
#print irreducibleComponents
#print topologicalKrullDim
#print Boundary.Projective.CLine
#print Boundary.Projective.RLine
#print Boundary.Projective.nonzeroSet
#print Boundary.Projective.zariski
#print Boundary.Projective.extend
#print Boundary.Projective.inclusion
#print Boundary.Projective.real
#print Boundary.Projective.inside
#print Boundary.Projective.boundary
#print Boundary.Projective.algebraic
#print Boundary.Projective.divisor
#print Boundary.Projective.regularize
#print Boundary.Projective.piece
#print Boundary.Projective.definedOverReal
#print Boundary.Projective.signs
#print Boundary.Projective.atlas
#print Boundary.Projective.Region
#print Boundary.Projective.Recursive
#print Boundary.Projective.Atlases
#print Boundary.Projective.Labels
#print Boundary.Projective.minors
#print Boundary.Projective.grass
#print Boundary.Projective.tree
#print Boundary.Projective.RegionTest
#print Boundary.Projective.AtlasTest
#print Boundary.Projective.mapPlane
#print Boundary.Projective.model
#print Boundary.Projective.frameLine
#print Boundary.Projective.embed

#check @Audit.zariski_closure
#print axioms Audit.zariski_closure
#check @Audit.real_interior
#print axioms Audit.real_interior
#check @Audit.divisor_eq
#print axioms Audit.divisor_eq
#check @Audit.zero
#print axioms Audit.zero
#check @Audit.successor
#print axioms Audit.successor
#check @Audit.atlas_successor
#print axioms Audit.atlas_successor
#check @Boundary.Projective.extend_injective
#print axioms Boundary.Projective.extend_injective
#check @Boundary.Projective.inclusion_injective
#print axioms Boundary.Projective.inclusion_injective
#check @Boundary.Projective.Recursive.atlases
#print axioms Boundary.Projective.Recursive.atlases
#check @Boundary.Projective.minors_ne_zero
#print axioms Boundary.Projective.minors_ne_zero
#check @Boundary.Projective.minors_ofReal
#print axioms Boundary.Projective.minors_ofReal
#check @Boundary.Projective.tree_subset
#print axioms Boundary.Projective.tree_subset
#check @Boundary.Projective.image_nonzero
#print axioms Boundary.Projective.image_nonzero
#check @Boundary.Projective.image_independent
#print axioms Boundary.Projective.image_independent
#check @Boundary.Projective.exists_image
#print axioms Boundary.Projective.exists_image
#check @Boundary.Projective.tree_range
#print axioms Boundary.Projective.tree_range
#check @Boundary.Projective.mem_model
#print axioms Boundary.Projective.mem_model
#check @Boundary.Projective.model_mono
#print axioms Boundary.Projective.model_mono
#check @Boundary.Projective.model_grass
#print axioms Boundary.Projective.model_grass
#check @Boundary.Projective.modelHomeomorph
#print axioms Boundary.Projective.modelHomeomorph
#check @Boundary.Projective.dimension_model
#print axioms Boundary.Projective.dimension_model
#check @Boundary.Projective.model_closed
#print axioms Boundary.Projective.model_closed
#check @Boundary.Projective.model_closure
#print axioms Boundary.Projective.model_closure
#check @Boundary.Projective.component_image
#print axioms Boundary.Projective.component_image
#check @Boundary.Projective.model_component
#print axioms Boundary.Projective.model_component
#check @Boundary.Projective.real_nonzero
#print axioms Boundary.Projective.real_nonzero
#check @Boundary.Projective.inclusion_frame
#print axioms Boundary.Projective.inclusion_frame
#check @Boundary.Projective.frameLine_iff
#print axioms Boundary.Projective.frameLine_iff
#check @Boundary.Projective.embed_injective
#print axioms Boundary.Projective.embed_injective
#check @Boundary.Projective.embed_continuous
#print axioms Boundary.Projective.embed_continuous
#check @Boundary.Projective.embed_closed
#print axioms Boundary.Projective.embed_closed
#check @Boundary.Projective.real_ratios_of_inclusion
#print axioms Boundary.Projective.real_ratios_of_inclusion
#check @Boundary.Projective.real_model
#print axioms Boundary.Projective.real_model
#check @Boundary.Projective.tree_model
#print axioms Boundary.Projective.tree_model
#check @Boundary.Projective.inside_eq
#print axioms Boundary.Projective.inside_eq
#check @Boundary.Projective.regularize_eq
#print axioms Boundary.Projective.regularize_eq
#check @Boundary.Projective.inside_model
#print axioms Boundary.Projective.inside_model
#check @Boundary.Projective.regularize_model
#print axioms Boundary.Projective.regularize_model
#check @Boundary.Projective.boundary_model
#print axioms Boundary.Projective.boundary_model
#check @Boundary.Projective.piece_model
#print axioms Boundary.Projective.piece_model
#check @Boundary.Projective.inclusion_model
#print axioms Boundary.Projective.inclusion_model
#check @Boundary.Projective.algebraic_model
#print axioms Boundary.Projective.algebraic_model
#check @Boundary.Projective.divisor_model
#print axioms Boundary.Projective.divisor_model
#check @Boundary.Projective.atlas_model
#print axioms Boundary.Projective.atlas_model
#check @Boundary.Projective.propagate
#print axioms Boundary.Projective.propagate
#check @Boundary.Projective.at_four
#print axioms Boundary.Projective.at_four
#check @Boundary.Projective.fails_near
#print axioms Boundary.Projective.fails_near
#check @Boundary.Projective.open_counterexamples
#print axioms Boundary.Projective.open_counterexamples
#check @Boundary.Projective.counterexample
#print axioms Boundary.Projective.counterexample
#check @Boundary.Projective.no_atlases
#print axioms Boundary.Projective.no_atlases
#check @Boundary.Projective.no_regions
#print axioms Boundary.Projective.no_regions
#check @Boundary.Projective.no_projective_recursion
#print axioms Boundary.Projective.no_projective_recursion
#check @Boundary.Projective.no_projective_atlases
#print axioms Boundary.Projective.no_projective_atlases
