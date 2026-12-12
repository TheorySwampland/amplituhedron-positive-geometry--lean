import Boundary.Separation
import Boundary.RowFamily
import Boundary.ClosedData
import Boundary.FourStep
import Boundary.Necessary
import Boundary.RowPositive
import Boundary.Reflection
import Boundary.Sign
import Boundary.Continuation
import Boundary.Sample
import Boundary.Normalize
import Boundary.Bracket
import Boundary.Transversal
import Boundary.Basis
import Boundary.Generic
import Boundary.ParameterOpen
import Boundary.Central
import Boundary.RankDrop
import Boundary.LocalDimension
import Boundary.ClosedLeaf
import Boundary.MatrixRational
import Boundary.Bichart
import Boundary.Inverse

/-! Verification of the local ingredients. This file imports no challenge. -/
attribute [local irreducible] Boundary.Positive Matrix.det
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true
open Boundary
#print Boundary.Positive
#print Boundary.SourceFrame
#print Boundary.RealZariskiOpen
#print Boundary.GenericPositive
#print Boundary.EverySize
#print Boundary.Affine.equations
#print Boundary.Affine.realLocus
#print Boundary.Affine.ri
#print Boundary.Affine.boundary
#print Boundary.Affine.induced
#print Boundary.Affine.Component
#print Boundary.Affine.RegularRegion
#print Boundary.Affine.Required
#print Boundary.StrictCore
#print Boundary.Transversal.MinorsVanish
#print Boundary.Transversal.disc
#check @Boundary.positive_isOpen
#print axioms Boundary.positive_isOpen
#check @Boundary.RealZariskiOpen.meets
#print axioms Boundary.RealZariskiOpen.meets
#check @Boundary.not_everySize_of_failure_near
#print axioms Boundary.not_everySize_of_failure_near
#check @Boundary.Affine.Required.descend
#print axioms Boundary.Affine.Required.descend
#check @Boundary.Pivot.param_get
#print axioms Boundary.Pivot.param_get
#check @Boundary.Pivot.isOpen_strict
#print axioms Boundary.Pivot.isOpen_strict
#check @Boundary.Pivot.openSource_eq_scale
#print axioms Boundary.Pivot.openSource_eq_scale
#check @Boundary.Pivot.param_opening_nonneg_iff
#print axioms Boundary.Pivot.param_opening_nonneg_iff
#check @Boundary.Pivot.Family.inverse_forward
#print axioms Boundary.Pivot.Family.inverse_forward
#check @Boundary.Pivot.Family.forward_inverse
#print axioms Boundary.Pivot.Family.forward_inverse
#check @Boundary.Transversal.graph_certificate
#print axioms Boundary.Transversal.graph_certificate
#check @Boundary.Transversal.minors_of_kernel
#print axioms Boundary.Transversal.minors_of_kernel
#check @Boundary.Transversal.eq_zero_of_minors
#print axioms Boundary.Transversal.eq_zero_of_minors
#check @Boundary.centralGraph_mem_of_eventually
#print axioms Boundary.centralGraph_mem_of_eventually
#check @Boundary.centralEight
#print axioms Boundary.centralEight
#check @Boundary.exists_eight_patch
#print axioms Boundary.exists_eight_patch

section
#check @no_antipodal_map_sphere_succ
#print axioms no_antipodal_map_sphere_succ
#check @Boundary.no_injection_of_lt
#print axioms Boundary.no_injection_of_lt
#check @Boundary.no_injection_12_8
#print axioms Boundary.no_injection_12_8
#check @Boundary.chart_patch_contradiction
#print axioms Boundary.chart_patch_contradiction
#check @Boundary.chart_patch_12_8
#print axioms Boundary.chart_patch_12_8

end

section

open Boundary.Affine

#check @RatOn
#print RatOn
#check @RatOn.comp
#print axioms RatOn.comp
#check @RatOn.continuousOn
#print axioms RatOn.continuousOn
#check @RatOn.zero_equation
#print axioms RatOn.zero_equation
#check @RatOn.eq_zero_of_mem_realLocus_of_le
#print axioms RatOn.eq_zero_of_mem_realLocus_of_le
#check @RatOn.eq_zero_of_mem_realLocus
#print axioms RatOn.eq_zero_of_mem_realLocus
#check @RatOn.matrix_mul
#print axioms RatOn.matrix_mul
#check @RatOn.matrix_det
#print axioms RatOn.matrix_det
#check @RatOn.matrix_adjugate
#print axioms RatOn.matrix_adjugate
#check @RatOn.matrix_inv
#print axioms RatOn.matrix_inv
#check @RatOn.vecMul
#print axioms RatOn.vecMul
#check @RatOn.mulVec
#print axioms RatOn.mulVec

end

section

open Boundary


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

end

section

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

end


#check @minor_of_row_relation
#print axioms Boundary.minor_of_row_relation
#check @exists_omit_pair
#print axioms Boundary.exists_omit_pair
#check @sample_minor
#print axioms Boundary.sample_minor
#check @sample_positive
#print axioms Boundary.sample_positive
#check @normalized_minor
#print axioms Boundary.normalized_minor
#check @normalized_positive
#print axioms Boundary.normalized_positive
#check @continuousAt_normalized_of_ne
#print axioms Boundary.continuousAt_normalized_of_ne
#check @headBlock_normalized
#print axioms Boundary.headBlock_normalized
#check @normalized_mul_headBlock
#print axioms Boundary.normalized_mul_headBlock
#check @externalLeaf_sample
#print axioms Boundary.externalLeaf_sample


#check @OAI.Problem336.CauchyBinet.det_mul_eq_sum_principal_minors
#print axioms OAI.Problem336.CauchyBinet.det_mul_eq_sum_principal_minors
#check @Boundary.det_stack_mul_left
#print axioms Boundary.det_stack_mul_left
#check @Boundary.det_joinRows_pos
#print axioms Boundary.det_joinRows_pos
#check @Boundary.bracket_expansion
#print axioms Boundary.bracket_expansion
#check @Boundary.wallTerm_cases
#print axioms Boundary.wallTerm_cases
#check @Boundary.bracket_nonneg
#print axioms Boundary.bracket_nonneg
#check @Boundary.bracket_lower_bound
#print axioms Boundary.bracket_lower_bound
#check @Boundary.bracket_pos
#print axioms Boundary.bracket_pos
#check @Boundary.bracket_eq_zero_iff
#print axioms Boundary.bracket_eq_zero_iff
#check @Boundary.bracket_mul_nonneg
#print axioms Boundary.bracket_mul_nonneg
#check @Boundary.bracket_div_nonneg
#print axioms Boundary.bracket_div_nonneg
#check @Boundary.bracket_smul_of_row
#print axioms Boundary.bracket_smul_of_row
#check @Boundary.bracket_eq_zero_of_support
#print axioms Boundary.bracket_eq_zero_of_support
#check @Boundary.Pivot.det_stack_pivot
#print axioms Boundary.Pivot.det_stack_pivot
#check @Boundary.Pivot.coord_mul_left
#print axioms Boundary.Pivot.coord_mul_left
#check @Boundary.Transversal.reference_normalize
#print axioms Boundary.Transversal.reference_normalize
#check @Boundary.Transversal.reference_third
#print axioms Boundary.Transversal.reference_third
#check @Boundary.Transversal.reference_fourth
#print axioms Boundary.Transversal.reference_fourth
#check @Boundary.Transversal.Valid.eventually
#print axioms Boundary.Transversal.Valid.eventually
#check @Boundary.Transversal.Valid.rigid
#print axioms Boundary.Transversal.Valid.rigid

#check @Boundary.Affine.prime_equations_image_slice
#print axioms Boundary.Affine.prime_equations_image_slice
#check @Boundary.Affine.equations_image_slice
#print axioms Boundary.Affine.equations_image_slice
#check @Boundary.Affine.FiniteSigns.boundary_strict
#print axioms Boundary.Affine.FiniteSigns.boundary_strict
#check @Boundary.Affine.RegularRegion.component
#print axioms Boundary.Affine.RegularRegion.component
#check @Boundary.Affine.finiteSigns_iff_basicUnion
#print axioms Boundary.Affine.finiteSigns_iff_basicUnion
#check @Boundary.Pivot.rowSource_sourceFrame
#print axioms Boundary.Pivot.rowSource_sourceFrame
#check @Boundary.Pivot.rowSource_left_pos
#print axioms Boundary.Pivot.rowSource_left_pos
#check @Boundary.Pivot.rowSource_right_pos
#print axioms Boundary.Pivot.rowSource_right_pos
#check @Boundary.Pivot.rowSource_denominator_pos
#print axioms Boundary.Pivot.rowSource_denominator_pos
#check @Boundary.Pivot.det_reflected_residual
#print axioms Boundary.Pivot.det_reflected_residual
#check @Boundary.Pivot.Family.Good.reflected
#print axioms Boundary.Pivot.Family.Good.reflected
#check @Boundary.Pivot.boundary_of_reflected
#print axioms Boundary.Pivot.boundary_of_reflected

#print Boundary.Window
#print Boundary.Window.face
#print Boundary.Follows
#print Boundary.Orthant
#print Boundary.FourStep.Chain
#print Boundary.chartImage
#print Boundary.Necessary
#print Boundary.GenericRecursion
#check @Boundary.Window.face_inv
#print axioms Boundary.Window.face_inv
#check @Boundary.Window.face_mem_of_source
#print axioms Boundary.Window.face_mem_of_source
#check @Boundary.Window.face_lt_insert
#print axioms Boundary.Window.face_lt_insert
#check @Boundary.Window.dim_lower
#print axioms Boundary.Window.dim_lower
#check @Boundary.Window.dim_exact
#print axioms Boundary.Window.dim_exact
#check @Boundary.Orthant.boundary_mem
#print axioms Boundary.Orthant.boundary_mem
#check @Boundary.Orthant.active_ri
#print axioms Boundary.Orthant.active_ri
#check @Boundary.Orthant.advance
#print axioms Boundary.Orthant.advance
#check @Boundary.Orthant.component
#print axioms Boundary.Orthant.component
#check @Boundary.FourStep.chain_of_parents
#print axioms Boundary.FourStep.chain_of_parents
#check @Boundary.FourStep.descend_four
#print axioms Boundary.FourStep.descend_four
#check @Boundary.GenericRecursion.of_everySize
#print axioms Boundary.GenericRecursion.of_everySize

#print Boundary.OpenData
#print Boundary.ClosedData
#check @Boundary.openData_joint
#print axioms Boundary.openData_joint
#check @Boundary.closedData_joint
#print axioms Boundary.closedData_joint
#check @Boundary.eventually_bothData
#print axioms Boundary.eventually_bothData
#check @Boundary.bothData_rectangle
#print axioms Boundary.bothData_rectangle
#check @Boundary.RealZariskiOpen.meets_bothData
#print axioms Boundary.RealZariskiOpen.meets_bothData

#print Boundary.Pivot.rowSpace
#print Boundary.Pivot.rowFamily
#check @Boundary.Pivot.rowSpace_le_iff
#print axioms Boundary.Pivot.rowSpace_le_iff
#check @Boundary.Pivot.sourceFrame_finrank
#print axioms Boundary.Pivot.sourceFrame_finrank
#check @Boundary.Pivot.rowSpace_eq_lift_iff
#print axioms Boundary.Pivot.rowSpace_eq_lift_iff
#check @Boundary.Pivot.original_image_chart_iff
#print axioms Boundary.Pivot.original_image_chart_iff
#check @Boundary.Pivot.contains_central_iff
#print axioms Boundary.Pivot.contains_central_iff
#check @Boundary.Pivot.rowFamily_forward
#print axioms Boundary.Pivot.rowFamily_forward
#check @Boundary.Pivot.rowFamily_good_iff
#print axioms Boundary.Pivot.rowFamily_good_iff
#check @Boundary.Pivot.rowFamily_good
#print axioms Boundary.Pivot.rowFamily_good

#print Boundary.rowEquations
#print Boundary.referencePoint
#check @Boundary.central_of_rowEquations
#print axioms Boundary.central_of_rowEquations
#check @Boundary.eventually_central_of_rowEquations
#print axioms Boundary.eventually_central_of_rowEquations
#check @Boundary.mem_ri_induced_of_local_boundary
#print axioms Boundary.mem_ri_induced_of_local_boundary
#check @Boundary.eventually_central_equalities
#print axioms Boundary.eventually_central_equalities
#check @Boundary.not_chart_of_central_patch
#print axioms Boundary.not_chart_of_central_patch
#check @Boundary.not_required_of_rowEquations
#print axioms Boundary.not_required_of_rowEquations
#check @Boundary.parent_not_required_of_rowEquations
#print axioms Boundary.parent_not_required_of_rowEquations
#check @Boundary.valid_referencePoint
#print axioms Boundary.valid_referencePoint
