import Boundary.Factor

attribute [local irreducible] Boundary.Positive Matrix.det Boundary.openSource Boundary.bracket

set_option pp.universes true
set_option pp.piBinderTypes true
set_option pp.funBinderTypes true

#print Boundary.stack
#print Boundary.bracket
#print Boundary.TwoPairs
#print Boundary.joinRows
#print Boundary.selector
#print Boundary.wallTerm
#print Boundary.wallLabels
#print Boundary.denominatorLabels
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
#check @Boundary.bracket_openSource_zero
#print axioms Boundary.bracket_openSource_zero
#check @Boundary.bracket_openSource_factor
#print axioms Boundary.bracket_openSource_factor
#check @Boundary.bracket_openSource_pos
#print axioms Boundary.bracket_openSource_pos
#check @Boundary.bracket_openSource_denominator
#print axioms Boundary.bracket_openSource_denominator
#check @Boundary.bracket_openSource_coeff_pos
#print axioms Boundary.bracket_openSource_coeff_pos
#check @Boundary.eventually_bracket_openSource
#print axioms Boundary.eventually_bracket_openSource
#check @Boundary.openSource_image_iff
#print axioms Boundary.openSource_image_iff
#check @Boundary.opening_nonneg_of_source
#print axioms Boundary.opening_nonneg_of_source
#check @Boundary.eventually_openSource_image_iff
#print axioms Boundary.eventually_openSource_image_iff
