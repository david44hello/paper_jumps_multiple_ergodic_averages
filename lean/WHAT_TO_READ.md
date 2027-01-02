# What to Read — Lean 4 Partial Formalization Guide (Version 1)

This guide explains the structure, trust surface, explicit typed inputs, and exact scope boundaries
of the **22** machine-checked compared theorems in `JumpsMultipleErgodic` (matching **version 1**
of the paper).

## 1. Trust Surface (`JumpsMultipleErgodic/Defs/`)

All custom definitions appearing in the `22` compared theorem statements live in four definition
files:

- `JumpsMultipleErgodic/Defs/Common.lean`:
  - `CommutingMeasurePreserving`, `CommutingAutomorphisms`: commuting probability-preserving maps
    and invertible measurable equivalences.
  - `multipleErgodicAvg`, `multipleErgodicAvgAuto`: `A_N(x) = N⁻¹ ∑_{n=1}^N ∏_i f_i(S_i^n x)`.
  - `JumpChain`, `jumpCountOn`, `jumpCountNat`, `IncChain`, `rVariationOn`, `rVariation`,
    `quadVarStarSq`, `quadVarStar`, `jumpSeminorm2On`, `jumpSeminorm2`: disjoint jump counts,
    pointwise `r`-variation, augmented quadratic variation `V_2^*`, and `L^2` jump seminorm `J_2`.
- `JumpsMultipleErgodic/Defs/Markov.lean`:
  - `MarkovOp ν`: probability-preserving Markov kernel and induced `L^2(ν)` contraction.
  - `opProd`, `lazyStep`, `formDefectSq`, `dirichletForm`, `SpectrumInIcc`, `SatisfiesFormBound`,
    `NormalAngleCondition`, `numericalRange`.
  - **Explicitly typed published classical inputs (zero custom axioms):**
    - `RotaInput ν`: finite-horizon Rota dilation for symmetric/reversible Markov chains
      (Rota 1962), taking a reversible chain of length `N` to a probability space `(Ω, ℙ)` with
      conditional expectations `E_n` satisfying `E_0(E_n(g ∘ π)) = (B_0 ⋯ B_{n-1} g) ∘ π`.
    - `MartingaleMaxVarInput`: Doob's `L^2` maximal inequality and Lépingle's `L^2` `r`-variation
      inequality (`r > 2`) for finite discrete reversed martingales (Lépingle 1976).
- `JumpsMultipleErgodic/Defs/BoxNorm.lean`:
  - `autoPow`, `mulDiff`, `iteratedMulDiff`, `boxDirs`, `intCube`, `triWeight`.
  - `gammaBoxPow`, `gammaBox` (symmetric finite box norm `Γ_L`), `betaBoxPow`, `betaBox`
    (asymmetric finite box norm `β_L`), `twoBoxProd` (`P_r = Γ_{1,r}^2 Γ_{2,r}^2`), and
    `finiteCubeBoxPow` (`‖F‖_□^{2^k}`).
- `JumpsMultipleErgodic/Defs/Digits.lean`:
  - `dirichletMean`, `digitAvgFun`, and `tailProd`.

`JumpsMultipleErgodic/Witnesses.lean` compiles five concrete non-vacuity witnesses on `Bool` with
the uniform probability measure (`witnessCommutingAutos`, `witnessCommutingMP`,
`witness_L2_nontrivial`, `witness_avg_const_one`, `witness_gammaBoxPow_const_one`), confirming
that the core structures are populated and agree with standard values.

## 2. Theorem-by-Theorem Guide (`22` Compared Statements)

### Box Norms and Two-Box Quadratic Variation (Sections 1 & 8 — 100% Unconditional)
1. `BoxTwoFaces.two_faces_inequality` — Finite-cube two-faces Cauchy–Schwarz inequality on `Fin r`
   for `k ≥ 2` (`‖r^{-(k+1)} ∑ D(a) ∏ F_i(a, v)‖ ≤ ‖D‖_2 ‖F_0‖_□ ‖F_1‖_□`).
2. `BoxTwoFaces.gammaBoxPow_nonneg` — Nonnegativity of `Γ_L^{2^k}(g)` for `k ≥ 1`, proved via
   exact identification with the integrated orbit cube box power.
3. `BoxTwoFaces.interval_mean_l2_bound` — Sharp-interval dyadic polynomial decomposition bounding
   any length-`2^m` interval mean in `L^2(μ)` by `C_k ∑_{j=0}^m (2^j / 2^m) √(P_{2^j})`.
4. `BoxTwoFaces.be_theorem_6_base` (**Theorem 8.6 on base `Y = X`**) — Quantitative dyadic
   quadratic variation bound `∫ V_2^*(A; [M, ∞))^2 dμ ≤ C_k ∑_j min(1, √(2^j / M)) P_{2^j}`.
5. `BoxTwoFaces.intro_thm_box` (**Theorem 1.4**) — Summability `∑_j Γ_{1,2^j}^2 Γ_{2,2^j}^2 < ∞`
   implies `A_N(x) → 0` a.e. and `V_2^*(A; [1, ∞))(x) < ∞` a.e.
6. `BoxSymmetric.gammaBox_perm`, `gammaBox_inv`, `gammaBox_dyadic_antitone`, `be_theorem_5_equiv`
   (**Theorem 8.5**) — Permutation invariance, direction-inversion invariance, dyadic monotonicity
   `Γ_{2^{n+1}} ≤ Γ_{2^n}`, and equivalence `c_k Γ_L ≤ β_L ≤ C_k Γ_L` for `k ≥ 2`.

### Products of Varying Commuting Markov Operators (Sections 1 & 11)
7. `MarkovReversible.ct_theorem_1` (**Theorem 11.1**, given `RotaInput`, `MartingaleMaxVarInput`) —
   `L^2` maximal bound `(1 + 12/δ) ‖f‖_2`, `r`-variation bound (`r > 2`), a.e. convergence, and
   `L^2` convergence for commuting reversible Markov products with spectrum in `[-1 + δ, 1]`.
8. `MarkovForm.ct_theorem_2`, `ct_theorem_2_normal` (**Theorem 11.2**, given `RotaInput`,
   `MartingaleMaxVarInput`) — Extension to non-reversible commuting Markov operators under the
   quadratic form bound `‖(I - A_j) f‖^2 ≤ C Re ⟨(I - A_j) f, f⟩` and normal Stolz angle condition.
9. `MarkovCounterex.proj_plus_nilpotent_numericalRange`, `no_weak_maximal_of_oscillation`
   (**Theorem 11.3 core**, unconditional) — Numerical range `W(A) ⊆ conv({1} ∪ {|w| ≤ 1/2})` and
   spectrum `{0, 1}` for `A = P + N` (`N^2 = 0`), plus failure of weak-type maximal inequalities.
10. `MarkovDigits.dirichletMean_bounds`, `exists_digitStep_markovOp` (**Theorem 11.4**, unconditional)
    and `ct_theorem_4_core` (given `RotaInput`, `MartingaleMaxVarInput`) — Dirichlet kernel lower
    bound `-1/2`, finite-Fourier construction of each symmetric digit-step Markov operator with
    spectrum in `[-1/2, 1]`, and convergence/variation/jump bounds for tail products `H_{m, n}`.
11. `MarkovDigits.ct_theorem_5_recurrence` (**Theorem 11.5 algebraic core**, unconditional) —
    Exact backward telescoping recurrence for `F_{m, n}` in terms of tail products and defects.
12. `MarkovJumps.martingale_jump_l2_direct` (unconditional), `ct_theorem_7_reversible`,
    `ct_theorem_7_form` (**Theorem 11.7**, given `RotaInput` only), and `intro_thm_markov`
    (**Theorem 1.5**, given `RotaInput`, `MartingaleMaxVarInput`) — Direct first-principles proof
    of the martingale `J_2` jump bound via Doob's upcrossing/martingale inequality (no external
    Bourgain jump axiom), yielding `J_2(P f) ≤ (16/δ) ‖f‖_2` and `16 C^2 ‖f‖_2` plus Theorem 1.5.

## 3. Explicit Boundaries of This Partial Release

This package is intentionally **partial**. It proves Theorems 1.4, 1.5, 8.5, 8.6 (on `Y = X`),
11.1, 11.2, 11.7, and the core analytic/operator theorems of 11.3–11.5. It does **not** formalize
Theorems 1.1–1.3, Sections 3–7, Theorems 8.1–8.4, 8.7 (or the fibered disintegration `Y → X` and
Bernoulli counterexample of Section 8.7), Sections 9–10, the concrete ergodic oscillation
construction of Theorem 11.3, the digit-shift reduction of Theorem 11.5, or Theorem 11.6. Every
classical theorem used as an input (`RotaInput`, `MartingaleMaxVarInput`) is explicitly typed as a
hypothesis parameter in the statement; there are zero custom axioms.
