import Boundary.Witness

open Boundary

set_option pp.universes true
set_option pp.proofs false

#check @Boundary.addColumn_minor
#print axioms Boundary.addColumn_minor
#check @Boundary.minor_le_addColumn
#print axioms Boundary.minor_le_addColumn
#check @Boundary.Nonnegative.addColumn
#print axioms Boundary.Nonnegative.addColumn
#check @Boundary.SourceFrame.addColumn
#print axioms Boundary.SourceFrame.addColumn
#check @Boundary.core_minor_pos
#print axioms Boundary.core_minor_pos
#check @Boundary.sparse_minor
#print axioms Boundary.sparse_minor
#check @Boundary.sparse_minor_pos
#print axioms Boundary.sparse_minor_pos
#check @Boundary.sparse_minor_zero
#print axioms Boundary.sparse_minor_zero
#check @Boundary.sparse_nonnegative
#print axioms Boundary.sparse_nonnegative
#check @Boundary.sparse_sourceFrame
#print axioms Boundary.sparse_sourceFrame
#check @Boundary.openSource_sourceFrame
#print axioms Boundary.openSource_sourceFrame
#check @Boundary.openSource_nonnegative
#print axioms Boundary.openSource_nonnegative
#check @Boundary.openSource_support
#print axioms Boundary.openSource_support
#check @Boundary.openSource_denom
#print axioms Boundary.openSource_denom
#check @Boundary.openSource_denom_pos
#print axioms Boundary.openSource_denom_pos
#check @Boundary.openSource_witness
#print axioms Boundary.openSource_witness
#check @Boundary.openSource_witness_pos
#print axioms Boundary.openSource_witness_pos
