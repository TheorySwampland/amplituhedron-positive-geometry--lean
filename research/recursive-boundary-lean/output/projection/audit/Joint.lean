import Projection.Joint

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.Normal.CoordinateRing
#print Boundary.Normal.atRealPoint
#print Boundary.Normal.LocalRingAt
#print Boundary.Normal.NonNormalAt
#print Boundary.ABL.ChartTrace
#print Boundary.ABL.Obstruction
#print Boundary.ABL.BadLocalRing
#print Boundary.ABL.JointFailure

#check @Boundary.Normal.maximal_atRealPoint
#print axioms Boundary.Normal.maximal_atRealPoint
#check @Boundary.Normal.fourth_non_normal
#print axioms Boundary.Normal.fourth_non_normal
#check @Boundary.ABL.joint_of_selection
#print axioms Boundary.ABL.joint_of_selection
#check @Boundary.ABL.joint_of_data
#print axioms Boundary.ABL.joint_of_data
#check @Boundary.ABL.joint_near
#print axioms Boundary.ABL.joint_near
#check @Boundary.ABL.joint_in_every_open
#print axioms Boundary.ABL.joint_in_every_open
