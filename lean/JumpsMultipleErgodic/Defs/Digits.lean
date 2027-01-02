-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Markov
public import JumpsMultipleErgodic.Defs.BoxNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Definitions for Digit-Block Averages (`CT:Theorem 4` and `CT:Theorem 5`)

Defines:
- `dirichletMean`: Dirichlet mean `a_b(t) = (2b + 1)⁻¹ ∑_{a = -b}^b cos(a * t)`.
- `digitAvgFun`: symmetric single-digit averaging operator on `X → ℂ`.
- `tailProd`: tail operator product `A_m * A_{m+1} * ⋯ * A_{n-1}`.
-/

namespace JumpsMultipleErgodic.MarkovDigits

open MeasureTheory Finset JumpsMultipleErgodic.Markov JumpsMultipleErgodic.BoxNorm

noncomputable section

/-- Dirichlet mean `a_b(t) = (2b + 1)⁻¹ ∑_{a = -b}^b cos(a * t)` (`L7081`). -/
def dirichletMean (b : ℕ) (t : ℝ) : ℝ :=
  ((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), Real.cos ((a : ℝ) * t)

/-- Symmetric single-digit averaging operator on `X → ℂ`:
`(A_{S, d, b} f)(x) = (2b + 1)⁻¹ ∑_{a = -b}^b f(S^{a d} x)`. -/
def digitAvgFun {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (d b : ℕ)
    (f : X → ℂ) (x : X) : ℂ :=
  ((2 * b + 1 : ℂ))⁻¹ *
    ∑ a ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), f (autoPow S (a * (d : ℤ)) x)

/-- Tail product `tailProd A m n = A_m * A_{m+1} * ⋯ * A_{n-1}` (with `1` when `n ≤ m`). -/
def tailProd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℕ → H →L[ℂ] H) (m n : ℕ) : H →L[ℂ] H :=
  opProd (fun j => A (m + j)) (n - m)

end

end JumpsMultipleErgodic.MarkovDigits
