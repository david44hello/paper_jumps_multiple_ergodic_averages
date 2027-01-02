<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization of version 1: 22 theorems across Section 1 (Theorems 1.4 and 1.5), Section 8 (Theorems 8.5 and 8.6 on the base system), and Section 11 (Theorems 11.1, 11.2, 11.3, 11.4, 11.5, and 11.7) are machine-checked with zero custom axioms; 15 declarations (including Theorem 1.4, Theorem 8.5, Theorem 8.6 on the base system, the numerical-range and oscillation bounds for Theorem 11.3, the Dirichlet-mean and digit-step Markov realizations for Theorem 11.4, the recurrence of Theorem 11.5, and the direct martingale jump bound) are proved unconditionally, while 7 declarations (Theorems 1.5, 11.1, 11.2, 11.4 core, and 11.7) take published classical martingale/dilation inputs (`RotaInput` for Rota's dilation theorem and `MartingaleMaxVarInput` for Doob/Lépingle maximal and variation inequalities) as explicit typed hypotheses. Theorems 1.1, 1.2, 1.3, Sections 3–7, 8.1–8.4, 8.7, 9–10, and Theorem 11.6 are not yet formalized (full scope listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the main proof checker built and checked the library | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 22 compared theorems match their stated Lean declarations in `JumpsMultipleErgodicChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_jumps_multiple_ergodic_averages/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: *Jumps Are Rare in Multiple Ergodic Averages of Commuting Maps: On Average at Most a Power of log log N*

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_jumps_multiple_ergodic_averages).

Lean 4 source: https://github.com/david44hello/paper_jumps_multiple_ergodic_averages/tree/main/lean

Theorem numbers as in version 1 of the paper.

## Scope (Partial Formalization)

This folder contains a **partial** Lean 4 formalization of version 1 of the paper. The **22**
compared statements in `JumpsMultipleErgodicChallenge.lean` and `JumpsMultipleErgodic/` compile
with zero `sorry` in the proof library and zero custom axioms.

### Formalized and Machine-Checked (22 Compared Statements)

- **Introduction Headline Theorems (Section 1):**
  - **Theorem 1.4** (`JumpsMultipleErgodic.BoxTwoFaces.intro_thm_box`, unconditional): for any
    `k ≥ 2` commuting probability-preserving automorphisms `T_1, …, T_k` and measurable `|f_i| ≤ 1`,
    summability of `∑_{j=0}^∞ Γ_{1,2^j}^2 Γ_{2,2^j}^2 < ∞` implies almost everywhere convergence
    `A_N(x) → 0` and almost everywhere finite quadratic variation `V_2^*(A; [1, ∞))(x) < ∞`.
  - **Theorem 1.5** (`JumpsMultipleErgodic.MarkovJumps.intro_thm_markov`, given `RotaInput` and
    `MartingaleMaxVarInput`): for commuting reversible Markov operators `A_n` with spectrum in
    `[-1 + δ, 1]` (`0 < δ ≤ 1`), the non-autonomous products `P_n f = A_1 ⋯ A_n f` converge almost
    everywhere and in `L^2(ν)`, with maximal bound `‖sup_n |P_n f|‖_2 ≤ (1 + 12/δ) ‖f‖_2` and
    jump bound `J_2(P f) ≤ (16/δ) ‖f‖_2`.
- **Section 8 — Symmetric Finite Box Norms and Two-Box Quadratic Variation:**
  - **Theorem 8.5** (`JumpsMultipleErgodic.BoxSymmetric.gammaBox_perm`, `gammaBox_inv`,
    `gammaBox_dyadic_antitone`, `be_theorem_5_equiv`, unconditional): permutation invariance,
    direction-inversion invariance, dyadic monotonicity `Γ_{2^{n+1}}(g) ≤ Γ_{2^n}(g)`, and finite
    equivalence `c_k Γ_L(g) ≤ β_L(g) ≤ C_k Γ_L(g)` for all `k ≥ 2` and `L ≥ 1`.
  - **Theorem 8.6 (on base `Y = X`)** (`JumpsMultipleErgodic.BoxTwoFaces.two_faces_inequality`,
    `gammaBoxPow_nonneg`, `interval_mean_l2_bound`, `be_theorem_6_base`, unconditional): finite
    two-faces Cauchy–Schwarz inequality, nonnegativity of `Γ_L^{2^k}`, dyadic sharp-interval
    polynomial decomposition, and quantitative quadratic variation bound
    `∫ V_2^*(A; [M, ∞))^2 dμ ≤ C_k ∑_{j=0}^∞ min(1, √(2^j / M)) P_{2^j}`.
- **Section 11 — Products of Varying Commuting Markov Operators:**
  - **Theorem 11.1** (`JumpsMultipleErgodic.MarkovReversible.ct_theorem_1`, given `RotaInput` and
    `MartingaleMaxVarInput`): reversible commuting Markov products with spectra in `[-1 + δ, 1]`
    satisfy `L^2` maximal, `r`-variation (`r > 2`), a.e. convergence, and `L^2` convergence bounds.
  - **Theorem 11.2** (`JumpsMultipleErgodic.MarkovForm.ct_theorem_2`, `ct_theorem_2_normal`, given
    `RotaInput` and `MartingaleMaxVarInput`): non-reversible commuting Markov products under the
    quadratic form bound `‖(I - A_j) f‖^2 ≤ C Re ⟨(I - A_j) f, f⟩`, and its specialization to
    normal operators satisfying the Stolz angle condition `|1 - z| ≤ K (1 - |z|)`.
  - **Theorem 11.3 (core components)** (`JumpsMultipleErgodic.MarkovCounterex.proj_plus_nilpotent_numericalRange`,
    `no_weak_maximal_of_oscillation`, unconditional): numerical-range containment in
    `conv({1} ∪ {|w| ≤ 1/2})` and spectrum `{0, 1}` for `A = P + N` with `N^2 = 0`, together with
    failure of weak-type maximal inequalities from small-measure oscillation families.
  - **Theorem 11.4 (core components)** (`JumpsMultipleErgodic.MarkovDigits.dirichletMean_bounds`,
    `exists_digitStep_markovOp`, `ct_theorem_4_core`): Dirichlet mean bounds
    `-1/2 ≤ a_b(t) ≤ 1` (unconditional), finite-Fourier realization of each symmetric digit step
    as a reversible Markov operator with spectrum in `[-1/2, 1]` (unconditional), and full
    convergence, `r`-variation, and `J_2` jump bounds for the tail products `H_{m, n}` (given
    `RotaInput` and `MartingaleMaxVarInput`).
  - **Theorem 11.5 (algebraic backward recurrence)** (`JumpsMultipleErgodic.MarkovDigits.ct_theorem_5_recurrence`,
    unconditional): exact telescoping identity expressing `F_{m, n}` in terms of tail products and
    one-step defects.
  - **Theorem 11.7** (`JumpsMultipleErgodic.MarkovJumps.martingale_jump_l2_direct` unconditional;
    `ct_theorem_7_reversible` and `ct_theorem_7_form` given `RotaInput` only): first-principles proof
    of the martingale `L^2` jump seminorm bound `J_2 ≤ 2 ‖Z‖_2` (avoiding Bourgain's jump theorem
    as an external input), yielding `J_2(P f) ≤ (16/δ) ‖f‖_2` in the reversible case and
    `J_2(P f) ≤ 16 C^2 ‖f‖_2` under the form bound.

### Not Yet Formalized

This partial release does **not** formalize **Theorems 1.1, 1.2, 1.3**, **Sections 3–7**
(Theorems 3.1, 4.1–4.3, 5.1–5.5, Lemmas/Theorems 6.1–6.6, Theorems 7.1–7.2), **Theorems 8.1–8.4
and 8.7** (and the fibered extension `Y → X` and Bernoulli counterexample of Theorem 8.6),
**Sections 9–10** (Theorems 9.1–9.3, 10.1–10.6), the full concrete ergodic counterexample
construction in **Theorem 11.3**, the full digit-shift reduction of **Theorem 11.5**, or
**Theorem 11.6**.

## Files

- `JumpsMultipleErgodic/Defs/Common.lean` — Commuting maps/automorphisms, multiple ergodic averages,
  jump counts, `r`-variation, augmented quadratic variation `V_2^*`, and `L^2` jump seminorm `J_2`.
- `JumpsMultipleErgodic/Defs/Markov.lean` — Markov operators, operator products, form/spectral
  conditions, numerical range, and explicitly typed classical inputs (`RotaInput`,
  `MartingaleMaxVarInput`).
- `JumpsMultipleErgodic/Defs/BoxNorm.lean` — Integer powers `autoPow`, iterated multiplicative
  differences, symmetric/asymmetric finite box norms `Γ_L`, `β_L`, two-box product `P_r`, and
  finite-cube box power `finiteCubeBoxPow`.
- `JumpsMultipleErgodic/Defs/Digits.lean` — Dirichlet mean `dirichletMean`, digit-step average
  `digitAvgFun`, and tail operator product `tailProd`.
- `JumpsMultipleErgodic/Witnesses.lean` — Concrete compiled non-vacuity witnesses on `Bool` with
  uniform probability measure.
- `JumpsMultipleErgodic/Proofs/BoxTwoFaces.lean` — Two-faces inequality, `Γ_L^{2^k}` nonnegativity,
  convolved `L^2` bound, sharp-interval polynomial decomposition, Theorem 8.6 (on `Y = X`), and
  Theorem 1.4.
- `JumpsMultipleErgodic/Proofs/BoxSymmetric.lean` — Permutation/inversion invariance, dyadic
  monotonicity, and equivalence `c_k Γ_L ≤ β_L ≤ C_k Γ_L` (Theorem 8.5).
- `JumpsMultipleErgodic/Proofs/MarkovReversible.lean` — Lazy reversible step kernels, finite Rota
  representation, and Theorem 11.1.
- `JumpsMultipleErgodic/Proofs/MarkovForm.lean` — Form-bound splitting, normal Stolz angle
  implication, and Theorem 11.2.
- `JumpsMultipleErgodic/Proofs/MarkovCounterex.lean` — Nilpotent numerical-range bound and failure
  of weak-type maximal inequalities (Theorem 11.3 core).
- `JumpsMultipleErgodic/Proofs/MarkovDigits.lean` — Dirichlet kernel bounds, finite-Fourier
  digit-step Markov operator realization, Theorem 11.4 core, and Theorem 11.5 recurrence.
- `JumpsMultipleErgodic/Proofs/MarkovJumps.lean` — Direct first-principles martingale `J_2` jump
  bound, Theorem 11.7 (reversible and form-bound), and Theorem 1.5.
- `JumpsMultipleErgodicChallenge.lean`, `JumpsMultipleErgodicSolution.lean`, `comparator.json`,
  `PrintAxioms.lean` — Comparator specification and axiom-audit entrypoints.

## Verification

With Lean 4 (`v4.37.1`), run from this `lean/` directory:

```bash
lake build JumpsMultipleErgodic JumpsMultipleErgodicChallenge JumpsMultipleErgodicSolution
lake env lean PrintAxioms.lean
```

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
