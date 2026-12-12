import Boundary.ClosedLeaf

/-! Audit the two local sections without importing any challenge statement. -/

open Boundary.Reach

#print Decomposition
#print Reachable
#print ClosedDecomposition
#print ClosedReachable
#print graphOf
#print frameOf
#check @decompose
#check @decompose_ref
#check @eventually_reachable
#check @graphOf_frameOf
#check @frameOf_graphOf
#check @eventually_graph
#check @Closed.mix_quad
#check @Closed.compatible
#check @Closed.decompose_closed
#check @Closed.eventually_closed_of_ready
#check @eventually_closed_reachable
#check @eventually_closed_graph
#print axioms decompose
#print axioms decompose_ref
#print axioms eventually_reachable
#print axioms graphOf_frameOf
#print axioms frameOf_graphOf
#print axioms eventually_graph
#print axioms Closed.mix_quad
#print axioms Closed.compatible
#print axioms Closed.decompose_closed
#print axioms Closed.eventually_closed_of_ready
#print axioms eventually_closed_reachable
#print axioms eventually_closed_graph
