import Projection.Flag

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.ABL.tree
#print Boundary.ABL.real
#print Boundary.ABL.inside
#print Boundary.ABL.regularize
#print Boundary.ABL.boundarySet
#print Boundary.ABL.algebraicSet
#print Boundary.ABL.child
#print Boundary.ABL.boundaryPiece
#print Boundary.ABL.Region
#print Boundary.ABL.Step
#print Boundary.ABL.Stable
#print Boundary.ABL.RealFace
#print Boundary.ABL.Assigned
#print Boundary.ABL.FullFlag
#print Boundary.ABL.Obstruction
#print Boundary.ABL.FlagFailure

#check @Boundary.ABL.Assigned.strict
#print axioms Boundary.ABL.Assigned.strict
#check @Boundary.ABL.Assigned.included
#print axioms Boundary.ABL.Assigned.included
#check @Boundary.ABL.Assigned.approach
#print axioms Boundary.ABL.Assigned.approach
#check @Boundary.ABL.Assigned.proper
#print axioms Boundary.ABL.Assigned.proper
#check @Boundary.ABL.Assigned.signs
#print axioms Boundary.ABL.Assigned.signs
#check @Boundary.ABL.Assigned.region_iff
#print axioms Boundary.ABL.Assigned.region_iff
#check @Boundary.ABL.ChartTrace.global_dimension
#print axioms Boundary.ABL.ChartTrace.global_dimension
#check @Boundary.ABL.ChartTrace.assign
#print axioms Boundary.ABL.ChartTrace.assign
#check @Boundary.ABL.empty_face
#print axioms Boundary.ABL.empty_face
#check @Boundary.ABL.tree_real_face
#print axioms Boundary.ABL.tree_real_face
#check @Boundary.ABL.FullFlag.in_tree
#print axioms Boundary.ABL.FullFlag.in_tree
#check @Boundary.ABL.FullFlag.last_region
#print axioms Boundary.ABL.FullFlag.last_region
#check @Boundary.ABL.FullFlag.fails
#print axioms Boundary.ABL.FullFlag.fails
#check @Boundary.ABL.full_flag_of_chain
#print axioms Boundary.ABL.full_flag_of_chain
#check @Boundary.ABL.traced_flag
#print axioms Boundary.ABL.traced_flag
#check @Boundary.ABL.full_flag
#print axioms Boundary.ABL.full_flag
#check @Boundary.ABL.FlagFailure.four
#print axioms Boundary.ABL.FlagFailure.four
#check @Boundary.ABL.flag_failure_of_data
#print axioms Boundary.ABL.flag_failure_of_data
#check @Boundary.ABL.flags_near
#print axioms Boundary.ABL.flags_near
#check @Boundary.ABL.flags_open_family
#print axioms Boundary.ABL.flags_open_family
#check @Boundary.ABL.flags_in_every_open
#print axioms Boundary.ABL.flags_in_every_open
#check @Boundary.ABL.no_open_for_flags
#print axioms Boundary.ABL.no_open_for_flags
