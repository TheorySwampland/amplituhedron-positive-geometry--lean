import Projection

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
#print Boundary.Positive
#print Boundary.RealZariskiOpen
#print Boundary.Projective.SourceGrass
#print Boundary.Projective.nonnegative
#print Boundary.Projective.project
#print Boundary.Projective.pluckerPoint
#print Boundary.Projective.tree
#print Boundary.Projective.real
#print Boundary.Projective.inside
#print Boundary.Projective.boundary
#print Boundary.Projective.algebraic
#print Boundary.Projective.divisor
#print Boundary.Projective.regularize
#print Boundary.Projective.piece
#print Boundary.Projective.atlas
#print Boundary.Projective.Atlases
#print Boundary.Projective.Region
#print Boundary.Projective.Recursive
#print Boundary.Projective.Patch
#print Boundary.Projective.Step
#print Boundary.Projective.Flag
#print Boundary.Normal.AllNormal
#print Boundary.Normal.BadPatch
#print Boundary.Normal.BadPoint
#print Boundary.Canonical.Geometry
#print Boundary.Canonical.Oriented
#print Boundary.Canonical.Induced
#print Boundary.Canonical.RationalForm
#print Boundary.Canonical.Prescribed
#print Boundary.Canonical.IsCanonical
#print Boundary.Canonical.PositiveGeometry

#check @Boundary.positive_isOpen
#print axioms Boundary.positive_isOpen
#check @Boundary.sample_positive
#print axioms Boundary.sample_positive
#check @Boundary.RealZariskiOpen.meets
#print axioms Boundary.RealZariskiOpen.meets
#check @Boundary.Projective.project_submodule
#print axioms Boundary.Projective.project_submodule
#check @Boundary.Projective.project_rows
#print axioms Boundary.Projective.project_rows
#check @Boundary.Projective.projected_set
#print axioms Boundary.Projective.projected_set
#check @Boundary.Projective.complex_grass
#print axioms Boundary.Projective.complex_grass
#check @Boundary.Projective.real_grass
#print axioms Boundary.Projective.real_grass
#check @Boundary.Projective.exact_recursion
#print axioms Boundary.Projective.exact_recursion
#check @Boundary.Projective.Orient.every_oriented
#print axioms Boundary.Projective.Orient.every_oriented
#check @Boundary.Canonical.FieldForm.interpret_injective
#print axioms Boundary.Canonical.FieldForm.interpret_injective
#check @Boundary.Canonical.FieldForm.interpret_surjective
#print axioms Boundary.Canonical.FieldForm.interpret_surjective
#check @Boundary.Canonical.FieldForm.compare_nonzero
#print axioms Boundary.Canonical.FieldForm.compare_nonzero
#check @Boundary.Canonical.PositiveGeometry.recursive
#print axioms Boundary.Canonical.PositiveGeometry.recursive
#check @Boundary.Canonical.Line.interval_positive
#print axioms Boundary.Canonical.Line.interval_positive
#check @Boundary.Universal.central_family
#print axioms Boundary.Universal.central_family
#check @Boundary.Universal.boundary_patch
#print axioms Boundary.Universal.boundary_patch
#check @Boundary.Universal.locus_patch
#print axioms Boundary.Universal.locus_patch
#check @Boundary.Universal.all_positive
#print axioms Boundary.Universal.all_positive
#check @Boundary.Universal.all_fail
#print axioms Boundary.Universal.all_fail
#check @Boundary.Atlas.generic_input
#print axioms Boundary.Atlas.generic_input
#check @Boundary.Atlas.initial
#print axioms Boundary.Atlas.initial
#check @Boundary.Atlas.on_positive
#print axioms Boundary.Atlas.on_positive
#check @Boundary.Atlas.no_atlas_family
#print axioms Boundary.Atlas.no_atlas_family
#check @Boundary.Atlas.no_oriented_family
#print axioms Boundary.Atlas.no_oriented_family
