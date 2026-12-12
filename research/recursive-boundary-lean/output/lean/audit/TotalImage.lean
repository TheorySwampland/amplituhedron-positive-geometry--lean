import Boundary.TotalImage

/-! The source domain and the total rank-preserving amplituhedron map. -/
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.Nonnegative
#print Boundary.SourceFrame
#print Boundary.Positive
#print Boundary.CanOmit
#print Boundary.prepend
#print Boundary.spanRows
#print Boundary.NonnegativePlane
#print Boundary.Pivot.treeMap
#print Boundary.ABL.tree

#check @Boundary.first_omission
#print axioms Boundary.first_omission
#check @Boundary.forced_index
#print axioms Boundary.forced_index
#check @Boundary.prepend_minor
#print axioms Boundary.prepend_minor
#check @Boundary.prepend_hit
#print axioms Boundary.prepend_hit
#check @Boundary.exists_insertion
#print axioms Boundary.exists_insertion
#check @Boundary.extend_frame
#print axioms Boundary.extend_frame
#check @Boundary.square_product_term
#print axioms Boundary.square_product_term
#check @Boundary.square_product_pos
#print axioms Boundary.square_product_pos
#check @Boundary.drop_first_surjective
#print axioms Boundary.drop_first_surjective
#check @Boundary.product_full_rank
#print axioms Boundary.product_full_rank
#check @Boundary.product_plane
#print axioms Boundary.product_plane
#check @Boundary.map_spanRows
#print axioms Boundary.map_spanRows
#check @Boundary.nonnegative_image_dimension
#print axioms Boundary.nonnegative_image_dimension
#check @Boundary.Pivot.treeMap_rowSpace
#print axioms Boundary.Pivot.treeMap_rowSpace
#check @Boundary.Pivot.amplituhedron_range
#print axioms Boundary.Pivot.amplituhedron_range
#check @Boundary.ABL.tree_range
#print axioms Boundary.ABL.tree_range
#check @Boundary.ABL.no_open_for_range
#print axioms Boundary.ABL.no_open_for_range
