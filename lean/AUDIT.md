# Lean 4 Machine Audit — Version 1 (Partial Formalization)

- **Toolchain:** `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`), `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Compared declarations:** `22` (`15` unconditional `PROVED` + `7` `PROVED_GIVEN` taking explicitly typed published classical inputs `RotaInput` and/or `MartingaleMaxVarInput`).
- **Non-vacuity witnesses:** `5` compiled witnesses in `JumpsMultipleErgodic/Witnesses.lean`.
- **Custom axioms:** `0`.
- **Proof-library `sorry` count (`JumpsMultipleErgodic/`):** `0` (`JumpsMultipleErgodicChallenge.lean` contains `22` `sorry` placeholders matching `comparator.json`).
- **Kernel checks passed:**
  - `lake build JumpsMultipleErgodic JumpsMultipleErgodicChallenge JumpsMultipleErgodicSolution` — passed (`0` errors).
  - `lake env lean PrintAxioms.lean` — `27 / 27` declarations (`22` compared theorems + `5` witnesses) depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - `LEAN_NUM_THREADS=1 lake env leanchecker JumpsMultipleErgodic` — passed (exit `0`).
  - Comparator + standalone `nanoda 0.4.32` — `Your solution is okay!`.

## Compared Declarations (`22 / 22` Standard Axioms Only)

| # | Declaration | Paper Ref (v1) | Status | Axioms |
| --- | --- | --- | --- | --- |
| 1 | `JumpsMultipleErgodic.BoxTwoFaces.two_faces_inequality` | §8.7 (Thm 8.6) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 2 | `JumpsMultipleErgodic.BoxTwoFaces.gammaBoxPow_nonneg` | §1, §8.6–8.7 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 3 | `JumpsMultipleErgodic.BoxTwoFaces.interval_mean_l2_bound` | §8.7 (Thm 8.6) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 4 | `JumpsMultipleErgodic.BoxTwoFaces.be_theorem_6_base` | §8.7 Thm 8.6 (`Y = X`) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 5 | `JumpsMultipleErgodic.BoxTwoFaces.intro_thm_box` | §1 Thm 1.4 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 6 | `JumpsMultipleErgodic.BoxSymmetric.gammaBox_perm` | §8.6 Thm 8.5 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 7 | `JumpsMultipleErgodic.BoxSymmetric.gammaBox_inv` | §8.6 Thm 8.5 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 8 | `JumpsMultipleErgodic.BoxSymmetric.gammaBox_dyadic_antitone` | §8.6 Thm 8.5 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 9 | `JumpsMultipleErgodic.BoxSymmetric.be_theorem_5_equiv` | §8.6 Thm 8.5 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 10 | `JumpsMultipleErgodic.MarkovReversible.ct_theorem_1` | §11.1 Thm 11.1 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 11 | `JumpsMultipleErgodic.MarkovForm.ct_theorem_2` | §11.2 Thm 11.2 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 12 | `JumpsMultipleErgodic.MarkovForm.ct_theorem_2_normal` | §11.2 Thm 11.2 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 13 | `JumpsMultipleErgodic.MarkovCounterex.proj_plus_nilpotent_numericalRange` | §11.3 Thm 11.3 (core) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 14 | `JumpsMultipleErgodic.MarkovCounterex.no_weak_maximal_of_oscillation` | §11.3 Thm 11.3 (core) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 15 | `JumpsMultipleErgodic.MarkovDigits.dirichletMean_bounds` | §11.4 Thm 11.4 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 16 | `JumpsMultipleErgodic.MarkovDigits.exists_digitStep_markovOp` | §11.4 Thm 11.4 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 17 | `JumpsMultipleErgodic.MarkovDigits.ct_theorem_4_core` | §11.4 Thm 11.4 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 18 | `JumpsMultipleErgodic.MarkovDigits.ct_theorem_5_recurrence` | §11.5 Thm 11.5 (core) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 19 | `JumpsMultipleErgodic.MarkovJumps.martingale_jump_l2_direct` | §11.7 (Thm 11.7) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 20 | `JumpsMultipleErgodic.MarkovJumps.ct_theorem_7_reversible` | §11.7 Thm 11.7 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 21 | `JumpsMultipleErgodic.MarkovJumps.ct_theorem_7_form` | §11.7 Thm 11.7 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 22 | `JumpsMultipleErgodic.MarkovJumps.intro_thm_markov` | §1 Thm 1.5 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
