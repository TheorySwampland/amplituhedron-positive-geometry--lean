import Projection.Region
import Projection.Chain

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.ABL.Region
#print Boundary.ABL.tree
#print Boundary.Follows
#print Boundary.FourStep.Chain

#check @Boundary.ABL.real_grass
#print axioms Boundary.ABL.real_grass
#check @Boundary.ABL.relative_univ
#print axioms Boundary.ABL.relative_univ
#check @Boundary.ABL.inside_grass
#print axioms Boundary.ABL.inside_grass
#check @Boundary.ABL.tree_nonempty
#print axioms Boundary.ABL.tree_nonempty
#check @Boundary.ABL.tree_dense_interior
#print axioms Boundary.ABL.tree_dense_interior
#check @Boundary.ABL.tree_region
#print axioms Boundary.ABL.tree_region
#check @Boundary.Pivot.Projection.chain_of_closed_image
#print axioms Boundary.Pivot.Projection.chain_of_closed_image
#check @Boundary.Pivot.Projection.actual_chain
#print axioms Boundary.Pivot.Projection.actual_chain
