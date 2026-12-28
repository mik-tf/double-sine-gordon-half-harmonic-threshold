import DsgHalfHarmonic

/-!
# Axiom Audit for DsgHalfHarmonic

Confirms that audited theorems in the formalization depend ONLY on the standard
Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms DsgHalfHarmonic.darboux_AStar_A
#print axioms DsgHalfHarmonic.darboux_A_AStar
#print axioms DsgHalfHarmonic.U_1711_eq_U_R
#print axioms DsgHalfHarmonic.U_R_zero
#print axioms DsgHalfHarmonic.Q_1_zero
#print axioms DsgHalfHarmonic.W_R_sq_sub_deriv
#print axioms DsgHalfHarmonic.W_R_sq_add_deriv
#print axioms DsgHalfHarmonic.W_R_hasDeriv
#print axioms DsgHalfHarmonic.darboux_factorization_L0
#print axioms DsgHalfHarmonic.darboux_factorization_L1
#print axioms DsgHalfHarmonic.zero_mode_in_ker_A
#print axioms DsgHalfHarmonic.Q_1_lt_zero
#print axioms DsgHalfHarmonic.neg_two_sech2_lt_Q_1
#print axioms DsgHalfHarmonic.Q_1_sandwich
#print axioms DsgHalfHarmonic.Q_1_strictAnti_direct
#print axioms DsgHalfHarmonic.Q_1_hasDeriv_R
#print axioms DsgHalfHarmonic.Q_1_dR_neg
#print axioms DsgHalfHarmonic.Q_1_strictAnti_via_deriv
#print axioms DsgHalfHarmonic.at_most_one_bound_state_below_one
#print axioms DsgHalfHarmonic.H1_orth_sech_pos
#print axioms DsgHalfHarmonic.omega_D_sq_strictAnti
#print axioms DsgHalfHarmonic.at_most_one_crossing
#print axioms DsgHalfHarmonic.q_half_pos_and_lt_three_quarters
#print axioms DsgHalfHarmonic.neg_two_S_div_C_sq_lt_Q_1
#print axioms DsgHalfHarmonic.q_half_pos_of_tail_bound
#print axioms DsgHalfHarmonic.riccati_tail_stays_positive
#print axioms DsgHalfHarmonic.dsg_global_half_harmonic_uniqueness_and_enclosure
#print axioms DsgHalfHarmonic.const_neg_one_not_shot
#print axioms DsgHalfHarmonic.const_one_zero_not_shot
#print axioms DsgHalfHarmonic.ConsistencyWitness.hyperbolic_spectral_model_nonempty
#print axioms DsgHalfHarmonic.ConsistencyWitness.Q_toySpectralModel_omega2_ne_zero
#print axioms DsgHalfHarmonic.ConsistencyWitness.hyperbolic_spectral_model_QSqrt2_nonempty
#print axioms DsgHalfHarmonic.ConsistencyWitness.QSqrt2_omega2_zero_witness
#print axioms DsgHalfHarmonic.RationalWitness.R_20d_order
#print axioms DsgHalfHarmonic.RationalWitness.R_20d_width_lt_1e12
#print axioms DsgHalfHarmonic.RationalWitness.R_dbl_order
#print axioms DsgHalfHarmonic.RationalWitness.R_dbl_width_lt_1e12
#print axioms DsgHalfHarmonic.RationalWitness.R_20d_nested_in_dbl
#print axioms DsgHalfHarmonic.RationalWitness.slope_certified_in_window
#print axioms DsgHalfHarmonic.RationalWitness.witness_pythagorean
#print axioms DsgHalfHarmonic.RationalWitness.witness_Q1_sandwich
#print axioms DsgHalfHarmonic.RationalWitness.witness_tail_bound
