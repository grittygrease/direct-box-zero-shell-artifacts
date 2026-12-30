import VeluHalf2.FormalGroupJet
import VeluHalf2.FormalTateS1
import VeluHalf2.ComplexTateStep123
import VeluHalf2.DivPolyBridge
import VeluHalf2.VeluHalf2Main

-- FormalGroupJet (22 declarations)
#print axioms VeluHalf2.FormalGroupJet.formalGroup_w_unique_coeffs
#print axioms VeluHalf2.FormalGroupJet.formalGroup_w_exists_mod_X11
#print axioms VeluHalf2.FormalGroupJet.formalGroup_curve_eq_of_wt
#print axioms VeluHalf2.FormalGroupJet.formalGroup_xi_coeffs
#print axioms VeluHalf2.FormalGroupJet.formalGroup_omega_coeffs
#print axioms VeluHalf2.FormalGroupJet.formalGroup_log_mod_t5
#print axioms VeluHalf2.FormalGroupJet.formalGroup_log_rat
#print axioms VeluHalf2.FormalGroupJet.weierstrass_wp_laurent_coeffs
#print axioms VeluHalf2.FormalGroupJet.weierstrass_sigma_coeffs
#print axioms VeluHalf2.FormalGroupJet.t_over_sigma_weier_mod_t5
#print axioms VeluHalf2.FormalGroupJet.t_over_sigma_weier_mod_t5_char_ge5
#print axioms VeluHalf2.FormalGroupJet.local_sigma_log_jet_mod_z5
#print axioms VeluHalf2.FormalGroupJet.wp_second_deriv_of_ode
#print axioms VeluHalf2.FormalGroupJet.t_over_sigmaTilde_mod_t5
#print axioms VeluHalf2.FormalGroupJet.totDeg
#print axioms VeluHalf2.FormalGroupJet.mul_unit_preserves_vanishing_lt4_and_deg4
#print axioms VeluHalf2.FormalGroupJet.mul_vanishing_lt_add
#print axioms VeluHalf2.FormalGroupJet.mul_leading_part_eq
#print axioms VeluHalf2.FormalGroupJet.four_factor_sigma_leading_form
#print axioms VeluHalf2.FormalGroupJet.linear_form_subst_uniformizer
#print axioms VeluHalf2.FormalGroupJet.short_weierstrass_weight_u0
#print axioms VeluHalf2.FormalGroupJet.short_weierstrass_ratio_and_c4_weight_u0

-- FormalTateS1 (30 declarations)
#print axioms VeluHalf2.FormalTateS1.tri
#print axioms VeluHalf2.FormalTateS1.two_mul_tri
#print axioms VeluHalf2.FormalTateS1.tri_nonneg
#print axioms VeluHalf2.FormalTateS1.tri_neg
#print axioms VeluHalf2.FormalTateS1.tri_add_one
#print axioms VeluHalf2.FormalTateS1.tri_add
#print axioms VeluHalf2.FormalTateS1.tri_one_sub
#print axioms VeluHalf2.FormalTateS1.altSign
#print axioms VeluHalf2.FormalTateS1.prod_zpow_eq_zpow_sum
#print axioms VeluHalf2.FormalTateS1.altSign_add
#print axioms VeluHalf2.FormalTateS1.altSign_neg
#print axioms VeluHalf2.FormalTateS1.altSign_one
#print axioms VeluHalf2.FormalTateS1.altSign_one_sub
#print axioms VeluHalf2.FormalTateS1.altSign_sq
#print axioms VeluHalf2.FormalTateS1.altSign_eq_of_emod_eq
#print axioms VeluHalf2.FormalTateS1.thetaU
#print axioms VeluHalf2.FormalTateS1.summable_thetaU
#print axioms VeluHalf2.FormalTateS1.thetaU_inv
#print axioms VeluHalf2.FormalTateS1.thetaU_pair_inv
#print axioms VeluHalf2.FormalTateS1.thetaU_mul_q
#print axioms VeluHalf2.FormalTateS1.thetaU_mul_q_zpow
#print axioms VeluHalf2.FormalTateS1.tateRankMFactor
#print axioms VeluHalf2.FormalTateS1.rankM_exponents_check
#print axioms VeluHalf2.FormalTateS1.tateRankMFactor_period_shift_eq
#print axioms VeluHalf2.FormalTateS1.e2_exponent_cancellation
#print axioms VeluHalf2.FormalTateS1.lambdaWm_const_term_eq_one
#print axioms VeluHalf2.FormalTateS1.rankM_degree_parity_sigma_invariant
#print axioms VeluHalf2.FormalTateS1.subsetSign
#print axioms VeluHalf2.FormalTateS1.galois_trace_reconstruction_S1
#print axioms VeluHalf2.FormalTateS1.cuspidal_rescaling_eq

-- ComplexTateStep123 (33 declarations)
#print axioms VeluHalf2.ComplexTateStep123.oddThetaSeries
#print axioms VeluHalf2.ComplexTateStep123.oddThetaSeries_eq_mul_thetaU_q
#print axioms VeluHalf2.ComplexTateStep123.oddThetaSeries_eq_neg_mul_thetaU
#print axioms VeluHalf2.ComplexTateStep123.summable_oddThetaSeries
#print axioms VeluHalf2.ComplexTateStep123.oddThetaSeries_eq_I_mul_theta1Prod
#print axioms VeluHalf2.ComplexTateStep123.oddThetaSeries_eq_deriv_mul_sigmaNormProd
#print axioms VeluHalf2.ComplexTateStep123.sigmaNormProd_eq_thetaU
#print axioms VeluHalf2.ComplexTateStep123.deriv_theta1Prod_zero_ne_zero
#print axioms VeluHalf2.ComplexTateStep123.transpose_mul_self_eq_smul
#print axioms VeluHalf2.ComplexTateStep123.LambdaV
#print axioms VeluHalf2.ComplexTateStep123.VSubgroup
#print axioms VeluHalf2.ComplexTateStep123.dvd_mulVec_iff_mem_LambdaV
#print axioms VeluHalf2.ComplexTateStep123.card_VSubgroup_eq_sq
#print axioms VeluHalf2.ComplexTateStep123.char_sum_VSubgroup
#print axioms VeluHalf2.ComplexTateStep123.epsM
#print axioms VeluHalf2.ComplexTateStep123.row_col_sum_odd
#print axioms VeluHalf2.ComplexTateStep123.step1_step2_theta_factorization
#print axioms VeluHalf2.ComplexTateStep123.step1_step2_sigma_factorization
#print axioms VeluHalf2.ComplexTateStep123.stangeSigmaNet3
#print axioms VeluHalf2.ComplexTateStep123.stangeSigmaNet3_exp_quad_invariant
#print axioms VeluHalf2.ComplexTateStep123.isEllipticNet_stangeSigmaNet3
#print axioms VeluHalf2.ComplexTateStep123.stangeSigmaNet3_base_values
#print axioms VeluHalf2.ComplexTateStep123.sigmaNormProd_add_two
#print axioms VeluHalf2.ComplexTateStep123.gamma_eq_neg_sigma_pow_ell
#print axioms VeluHalf2.ComplexTateStep123.uP_and_fTilde_sigma_eq
#print axioms VeluHalf2.ComplexTateStep123.indexPairA
#print axioms VeluHalf2.ComplexTateStep123.indexPairB
#print axioms VeluHalf2.ComplexTateStep123.indexPair_quad_identities
#print axioms VeluHalf2.ComplexTateStep123.sProd_sigma_eq_factorized
#print axioms VeluHalf2.ComplexTateStep123.c4Analytic
#print axioms VeluHalf2.ComplexTateStep123.c4Analytic_sq_eq_ell4_cusp_ratio
#print axioms VeluHalf2.ComplexTateStep123.fourFactorVeluLink_of_complex_tate
#print axioms VeluHalf2.ComplexTateStep123.complex_sprod_quartic_leading_form

-- DivPolyBridge (6 declarations)
#print axioms VeluHalf2.DivPolyBridge.zetaSigma
#print axioms VeluHalf2.DivPolyBridge.wpSigma
#print axioms VeluHalf2.DivPolyBridge.wpSigma_sub_eq
#print axioms VeluHalf2.DivPolyBridge.wpSigma_deriv_eq
#print axioms VeluHalf2.DivPolyBridge.stangeSigma_psi2_psi3_eq
#print axioms VeluHalf2.DivPolyBridge.eds_unique_of_init

-- VeluHalf2Main (1 declaration)
#print axioms VeluHalf2.thm_velu_half2_of_y1_descent
