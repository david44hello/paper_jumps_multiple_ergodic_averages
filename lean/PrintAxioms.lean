-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic

@[expose] public section

/-!
# Axiom Audit for `JumpsMultipleErgodic` (Version 1, Partial Formalization)

Verifies that all 22 compared declarations (and 5 non-vacuity witnesses) depend strictly on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

#print axioms JumpsMultipleErgodic.BoxTwoFaces.two_faces_inequality
#print axioms JumpsMultipleErgodic.BoxTwoFaces.gammaBoxPow_nonneg
#print axioms JumpsMultipleErgodic.BoxTwoFaces.interval_mean_l2_bound
#print axioms JumpsMultipleErgodic.BoxTwoFaces.be_theorem_6_base
#print axioms JumpsMultipleErgodic.BoxTwoFaces.intro_thm_box

#print axioms JumpsMultipleErgodic.BoxSymmetric.gammaBox_perm
#print axioms JumpsMultipleErgodic.BoxSymmetric.gammaBox_inv
#print axioms JumpsMultipleErgodic.BoxSymmetric.gammaBox_dyadic_antitone
#print axioms JumpsMultipleErgodic.BoxSymmetric.be_theorem_5_equiv

#print axioms JumpsMultipleErgodic.MarkovReversible.ct_theorem_1
#print axioms JumpsMultipleErgodic.MarkovForm.ct_theorem_2
#print axioms JumpsMultipleErgodic.MarkovForm.ct_theorem_2_normal
#print axioms JumpsMultipleErgodic.MarkovCounterex.proj_plus_nilpotent_numericalRange
#print axioms JumpsMultipleErgodic.MarkovCounterex.no_weak_maximal_of_oscillation
#print axioms JumpsMultipleErgodic.MarkovDigits.dirichletMean_bounds
#print axioms JumpsMultipleErgodic.MarkovDigits.exists_digitStep_markovOp
#print axioms JumpsMultipleErgodic.MarkovDigits.ct_theorem_4_core
#print axioms JumpsMultipleErgodic.MarkovDigits.ct_theorem_5_recurrence
#print axioms JumpsMultipleErgodic.MarkovJumps.martingale_jump_l2_direct
#print axioms JumpsMultipleErgodic.MarkovJumps.ct_theorem_7_reversible
#print axioms JumpsMultipleErgodic.MarkovJumps.ct_theorem_7_form
#print axioms JumpsMultipleErgodic.MarkovJumps.intro_thm_markov

#print axioms JumpsMultipleErgodic.Witnesses.witnessCommutingAutos
#print axioms JumpsMultipleErgodic.Witnesses.witnessCommutingMP
#print axioms JumpsMultipleErgodic.Witnesses.witness_L2_nontrivial
#print axioms JumpsMultipleErgodic.Witnesses.witness_avg_const_one
#print axioms JumpsMultipleErgodic.Witnesses.witness_gammaBoxPow_const_one
