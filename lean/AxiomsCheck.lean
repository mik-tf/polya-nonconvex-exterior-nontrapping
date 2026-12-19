import PolyaNonconvex

/-!
# Axiom Audit for PolyaNonconvex

Verifies that every exported theorem depends ONLY on standard Lean 4 kernel
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and
zero custom axioms.
-/

#print axioms PolyaNonconvex.p2p_mean_eq
#print axioms PolyaNonconvex.p2p_trig_fourier_eq
#print axioms PolyaNonconvex.p2p_zero_at_zero
#print axioms PolyaNonconvex.p2p_boundary_deficit
#print axioms PolyaNonconvex.p2p_rho1_deficit_pos_iff
#print axioms PolyaNonconvex.p2p_nonneg_margin_sq
#print axioms PolyaNonconvex.p2p_second_factor_ge
#print axioms PolyaNonconvex.p2p_nonneg
#print axioms PolyaNonconvex.vaalerN3_mean_eq
#print axioms PolyaNonconvex.vaalerN3_boundary_deficit
#print axioms PolyaNonconvex.vaalerN4_mean_eq
#print axioms PolyaNonconvex.vaalerN4_boundary_deficit
#print axioms PolyaNonconvex.p2_floor_deficit_rewrite
#print axioms PolyaNonconvex.p2_floor_threshold_pos_iff
#print axioms PolyaNonconvex.p2_floor_general_deficit_pos
#print axioms PolyaNonconvex.circle_quad_sos_nonneg
#print axioms PolyaNonconvex.vaalerP2Rat_lower_bound
#print axioms PolyaNonconvex.vaalerP2_ge_neg_one_fourteenth
#print axioms PolyaNonconvex.lemma1_special_angles_certified
#print axioms PolyaNonconvex.fin_psd_sum_nonneg
#print axioms PolyaNonconvex.positive_operator_trace_drop
#print axioms PolyaNonconvex.theorem_1a_nonconvex_one_sided_weyl
#print axioms PolyaNonconvex.theorem_1a_nonconvex_strict_polya
#print axioms PolyaNonconvex.theorem_1b_nonconvex_floor_weyl
#print axioms PolyaNonconvex.theorem_1b_nonconvex_floor_strict_polya
#print axioms PolyaNonconvex.theorem_1b_certified_vaalerP2_floor
#print axioms PolyaNonconvex.corollary_weakly_convex_p2plus
#print axioms PolyaNonconvex.theorem_2b_convex_N3_all_dim
#print axioms PolyaNonconvex.theorem_2b_convex_N4_dim2
#print axioms PolyaNonconvex.witnessNonconvex1a_satisfies_theorem_1a
#print axioms PolyaNonconvex.witnessNonconvex1b_satisfies_theorem_1b
#print axioms PolyaNonconvex.witnessConvexN3_satisfies_theorem_2b
#print axioms PolyaNonconvex.witnessConvexN4Dim2_satisfies_theorem_2b
