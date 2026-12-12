import Boundary.LeafRow

/- Query list for merging into the central audit after the dependencies compile. -/

open Boundary Boundary.Transversal Boundary.Pivot

#check @graph_certificate
#print axioms Boundary.Transversal.graph_certificate
#check @reference_third
#print axioms Boundary.Transversal.reference_third
#check @reference_fourth
#print axioms Boundary.Transversal.reference_fourth
#check @reference_neighborhood
#print axioms Boundary.Transversal.reference_neighborhood
#check @eq_zero_of_minors
#print axioms Boundary.Transversal.eq_zero_of_minors
#check @no_common
#print axioms Boundary.Transversal.no_common
#check @FourLeafRows.common
#print axioms Boundary.FourLeafRows.common
#check @rowEquations_of_vanishing
#print axioms Boundary.rowEquations_of_vanishing
#check @eventually_central_of_fourLeafRows
#print axioms Boundary.eventually_central_of_fourLeafRows
#check @fourLeafRows_normalized_sparse
#print axioms Boundary.Pivot.fourLeafRows_normalized_sparse
#check @fourLeafRows_changeFrame
#print axioms Boundary.Pivot.fourLeafRows_changeFrame
#check @sparseGraph_central_near
#print axioms Boundary.Pivot.sparseGraph_central_near
