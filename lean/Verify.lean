import PtolemaicTripodThresholds

/-!
# Axiom Audit (`Verify.lean`)

Prints `#print axioms` on every exported theorem in `PtolemaicTripodThresholds` to confirm
`0 sorry`, `0 native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler` absent), and standard
Lean 4 kernel axioms only.
-/

#print axioms PtolemaicTripodThresholds.mass_test_two_any
#print axioms PtolemaicTripodThresholds.mass_test_three_any
#print axioms PtolemaicTripodThresholds.tripod_sorted_bound
#print axioms PtolemaicTripodThresholds.tripod_coloring_bound
#print axioms PtolemaicTripodThresholds.wedgeK4K3_L3_upper_bound
#print axioms PtolemaicTripodThresholds.wedgeK4K3_tripod_attains_49_div_8
#print axioms PtolemaicTripodThresholds.wedgeWitnessD_five_square_sos
#print axioms PtolemaicTripodThresholds.wedgeK4K3_strict_ptolemaic_separation
#print axioms PtolemaicTripodThresholds.wedgeWitnessD_violates_berg_nikolaev
#print axioms PtolemaicTripodThresholds.wedgeWitnessD_constant_potential_and_l1_radius
#print axioms PtolemaicTripodThresholds.disjointK4K3_L3_upper_bound
#print axioms PtolemaicTripodThresholds.weightedK4K3_3_4_L3_upper_bound
#print axioms PtolemaicTripodThresholds.disjointWitnessD7_block_sos
#print axioms PtolemaicTripodThresholds.disjointK4K3_ptolemaic_eq_25_div_4
#print axioms PtolemaicTripodThresholds.disjointK4K3_cat0_cone_exceeds_L3
#print axioms PtolemaicTripodThresholds.disjointK4K3_cat0_cone_336_377_505
#print axioms PtolemaicTripodThresholds.disjointWitnessD7_violates_berg_nikolaev
#print axioms PtolemaicTripodThresholds.disjointK4K3_berg_nikolaev_box_and_sym_gap
