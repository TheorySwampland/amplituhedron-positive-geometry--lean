import Projection.Uniqueness

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print TauCeti.Manifold.OrientationLift
#print Boundary.Canonical.Parameter
#print Boundary.Canonical.affine
#print Boundary.Canonical.affinePart
#print Boundary.Canonical.ChartRing
#print Boundary.Canonical.Normal
#print Boundary.Canonical.DenseOpen
#print Boundary.Canonical.HolChart
#print Boundary.Canonical.HolChart.point
#print Boundary.Canonical.Smooth
#print Boundary.Canonical.ImmersionAt
#print Boundary.Canonical.Oriented
#print Boundary.Canonical.Oriented.chartSign
#print Boundary.Canonical.Oriented.reverse
#print Boundary.Canonical.inChart
#print Boundary.Canonical.HasSign
#print Boundary.Canonical.pointSign
#print Boundary.Canonical.face
#print Boundary.Canonical.half
#print Boundary.Canonical.innerSide
#print Boundary.Canonical.Collar
#print Boundary.Canonical.Induced
#print Boundary.Canonical.TopForm
#print Boundary.Canonical.TopForm.domain
#print Boundary.Canonical.TopForm.coefficient
#print Boundary.Canonical.TopForm.selected
#print Boundary.Canonical.TopForm.pull
#print Boundary.Canonical.TopForm.RationalOn
#print Boundary.Canonical.TopForm.NonzeroOn
#print Boundary.Canonical.TopForm.Same
#print Boundary.Canonical.TopForm.equivalence
#print Boundary.Canonical.RationalForm
#print Boundary.Canonical.Adapted
#print Boundary.Canonical.RegularAt
#print Boundary.Canonical.NoOtherPoles
#print Boundary.Canonical.LogCoefficient
#print Boundary.Canonical.SimpleAt
#print Boundary.Canonical.Residue

#check @Projectivization.mk_mem_affineOpen_iff
#print axioms Projectivization.mk_mem_affineOpen_iff
#check @Projectivization.isOpen_affineOpen
#print axioms Projectivization.isOpen_affineOpen
#check @Orientation.signBasis_neg
#print axioms Orientation.signBasis_neg
#check @TauCeti.Manifold.OrientationLift.sign_mul_sign
#print axioms TauCeti.Manifold.OrientationLift.sign_mul_sign
#check @TauCeti.Manifold.OrientationLift.signAt_of_mem
#print axioms TauCeti.Manifold.OrientationLift.signAt_of_mem
#check @Boundary.Canonical.affine_mk
#print axioms Boundary.Canonical.affine_mk
#check @Boundary.Canonical.affine_self
#print axioms Boundary.Canonical.affine_self
#check @Boundary.Canonical.DenseOpen.subset
#print axioms Boundary.Canonical.DenseOpen.subset
#check @Boundary.Canonical.DenseOpen.nonempty
#print axioms Boundary.Canonical.DenseOpen.nonempty
#check @Boundary.Canonical.DenseOpen.inter
#print axioms Boundary.Canonical.DenseOpen.inter
#check @Boundary.Canonical.Smooth.mem
#print axioms Boundary.Canonical.Smooth.mem
#check @Boundary.Canonical.Oriented.atlas
#print axioms Boundary.Canonical.Oriented.atlas
#check @Boundary.Canonical.Oriented.reverse_chartSign
#print axioms Boundary.Canonical.Oriented.reverse_chartSign
#check @Boundary.Canonical.pointSign_cases
#print axioms Boundary.Canonical.pointSign_cases
#check @Boundary.Canonical.pointSign_reverse
#print axioms Boundary.Canonical.pointSign_reverse
#check @Boundary.Canonical.face_last
#print axioms Boundary.Canonical.face_last
#check @Boundary.Canonical.face_zero
#print axioms Boundary.Canonical.face_zero
#check @Boundary.Canonical.HasSign.reverse
#print axioms Boundary.Canonical.HasSign.reverse
#check @Boundary.Canonical.Induced.reverse
#print axioms Boundary.Canonical.Induced.reverse
#check @Boundary.Canonical.TopForm.pull_comp
#print axioms Boundary.Canonical.TopForm.pull_comp
#check @Boundary.Canonical.TopForm.RationalOn.same
#print axioms Boundary.Canonical.TopForm.RationalOn.same
#check @Boundary.Canonical.TopForm.Same.symm
#print axioms Boundary.Canonical.TopForm.Same.symm
#check @Boundary.Canonical.TopForm.Same.trans
#print axioms Boundary.Canonical.TopForm.Same.trans
#check @Boundary.Canonical.LogCoefficient.unique_value
#print axioms Boundary.Canonical.LogCoefficient.unique_value
#check @Boundary.Canonical.SimpleAt.nonremovable
#print axioms Boundary.Canonical.SimpleAt.nonremovable
#check @Boundary.Canonical.SimpleAt.value
#print axioms Boundary.Canonical.SimpleAt.value
#check @Boundary.Canonical.Residue.genuine
#print axioms Boundary.Canonical.Residue.genuine
#check @Boundary.Canonical.Residue.nonzero
#print axioms Boundary.Canonical.Residue.nonzero
