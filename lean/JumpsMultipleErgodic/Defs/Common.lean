-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ENat.Basic

@[expose] public section

/-!
# Common definitions for `JumpsMultipleErgodic` (Version 1)

Core objects shared across sections of the paper:
- Commuting measure-preserving maps and automorphisms
- Multiple ergodic averages `A_N(x) = N⁻¹ ∑_{n=1}^N ∏_{i=1}^k f_i(S_i^n x)`
- Disjoint jump counts `J_ε^H`, `J_ε`, `N_λ`
- Pointwise `r`-variation `V^r`, augmented quadratic variation `V_2^*`,
  `L^2` jump seminorm `J_2`, and spatial-norm `r`-variation.
-/

namespace JumpsMultipleErgodic

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal

section ErgodicAverages

variable {X : Type*} [MeasurableSpace X]

/-- Commuting measure-preserving maps `S_1, ..., S_k` on `(X, μ)`. -/
structure CommutingMeasurePreserving {k : ℕ} (μ : Measure X) (S : Fin k → X → X) : Prop where
  measurePreserving : ∀ i : Fin k, MeasurePreserving (S i) μ μ
  commute : ∀ i j : Fin k, S i ∘ S j = S j ∘ S i

/-- Commuting probability-preserving automorphisms (invertible with measurable inverse). -/
structure CommutingAutomorphisms {k : ℕ} (μ : Measure X) (T : Fin k → X ≃ᵐ X) : Prop where
  measurePreserving : ∀ i : Fin k, MeasurePreserving (T i) μ μ
  commute : ∀ i j : Fin k, ∀ x : X, T i (T j x) = T j (T i x)

/-- Multiple ergodic average `A_N(x) = N⁻¹ ∑_{n=1}^N ∏_{i} f_i(S_i^n x)` for `N ≥ 1`
(and `0` for `N = 0`), matching equation `(1)` of the paper. -/
noncomputable def multipleErgodicAvg {k : ℕ} (S : Fin k → X → X) (f : Fin k → X → ℂ)
    (N : ℕ) (x : X) : ℂ :=
  if N = 0 then 0
  else ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, f i ((S i)^[n] x)

/-- Multiple ergodic average for automorphisms `T : Fin k → X ≃ᵐ X`. -/
noncomputable def multipleErgodicAvgAuto {k : ℕ} (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ)
    (N : ℕ) (x : X) : ℂ :=
  multipleErgodicAvg (fun i => T i) f N x

end ErgodicAverages

section JumpsAndVariation

/-- A valid chain of `m` ordered disjoint intervals `u_j < v_j ≤ u_{j+1}` inside `S : Set ℕ`
whose increments exceed `ε` in norm. Shared endpoints `v_j = u_{j+1}` are permitted. -/
structure JumpChain {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (S : Set ℕ)
    (ε : ℝ) (m : ℕ) where
  left : Fin m → ℕ
  right : Fin m → ℕ
  left_mem : ∀ j, left j ∈ S
  right_mem : ∀ j, right j ∈ S
  lt_pair : ∀ j, left j < right j
  ordered : ∀ (j : Fin m) (hj : j.1 + 1 < m), right j ≤ left ⟨j.1 + 1, hj⟩
  large : ∀ j, ε < ‖u (right j) - u (left j)‖

/-- Largest number `m ∈ ℕ∞` of ordered disjoint `ε`-jumps of `u` with endpoints in `S`. -/
noncomputable def jumpCountOn {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (S : Set ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : Nonempty (JumpChain u S ε m)), (m : ℕ∞)

/-- Jump count `J_ε^H` on `{1, ..., H}` (matching Section 1 of the paper). -/
noncomputable def jumpCountHorizon {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (H : ℕ) (ε : ℝ) : ℕ∞ :=
  jumpCountOn u (Set.Icc 1 H) ε

/-- Jump count `J_ε` over all positive integers `ℕ_{\ge 1}`. -/
noncomputable def jumpCountPos {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (ε : ℝ) : ℕ∞ :=
  jumpCountOn u {n : ℕ | 1 ≤ n} ε

/-- Jump count `N_λ` over all nonnegative integers `n ≥ 0` (matching Theorem `thm:intromarkov`
and Section 11.7). -/
noncomputable def jumpCountNat {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (lam : ℝ) : ℕ∞ :=
  jumpCountOn u Set.univ lam

/-- Jump count `N_λ` restricted to `{0, ..., N}`. -/
noncomputable def jumpCountFin {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (N : ℕ) (lam : ℝ) : ℕ∞ :=
  jumpCountOn u (Set.Iic N) lam

/-- A finite strictly increasing list of `l + 1` indices in `S : Set ℕ` (`l ≥ 0`). -/
structure IncChain (S : Set ℕ) (l : ℕ) where
  idx : Fin (l + 1) → ℕ
  mem : ∀ j, idx j ∈ S
  strictMono : StrictMono idx

/-- `r`-variation `V^r(u; S)` over `S : Set ℕ` as an `ℝ≥0∞` value:
`⨆_{n_0 < ... < n_l in S} (∑_{j=0}^{l-1} ‖u(n_{j+1}) - u(n_j)‖^r)^(1/r)`. -/
noncomputable def rVariationOn {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (u : ℕ → E) (S : Set ℕ) : ℝ≥0∞ :=
  ⨆ (l : ℕ) (c : IncChain S l),
    ENNReal.ofReal
      ((∑ j : Fin l, ‖u (c.idx j.succ) - u (c.idx j.castSucc)‖ ^ r) ^ (1 / r))

/-- `r`-variation `V^r(u : n ≥ 0)` over all `ℕ`. -/
noncomputable def rVariation {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (u : ℕ → E) : ℝ≥0∞ :=
  rVariationOn r u Set.univ

/-- `r`-variation `V^r(u : 0 ≤ n ≤ N)` up to finite horizon `N`. -/
noncomputable def rVariationFin {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (u : ℕ → E) (N : ℕ) : ℝ≥0∞ :=
  rVariationOn r u (Set.Iic N)

/-- Squared augmented quadratic variation `V_2^*(u; J)^2` on `J : Set ℕ`:
`sup_{N_0 < ... < N_l in J} (‖u(N_0)‖^2 + ∑_{j=0}^{l-1} ‖u(N_{j+1}) - u(N_j)‖^2)`,
matching equation `(3550)` of Section 8 (`BE:Section 1`). -/
noncomputable def quadVarStarSq {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (J : Set ℕ) : ℝ≥0∞ :=
  ⨆ (l : ℕ) (c : IncChain J l),
    ENNReal.ofReal
      (‖u (c.idx 0)‖ ^ 2 +
        ∑ j : Fin l, ‖u (c.idx j.succ) - u (c.idx j.castSucc)‖ ^ 2)

/-- Augmented quadratic variation `V_2^*(u; J) = (V_2^*(u; J)^2)^(1/2)`. -/
noncomputable def quadVarStar {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (J : Set ℕ) : ℝ≥0∞ :=
  (quadVarStarSq u J) ^ (1 / 2 : ℝ)

/-- `L^2` jump seminorm `J_2(v) = ⨆_{λ > 0} λ * (∫ x, N_λ(v · x) ∂ν)^(1/2)`
on a set of indices `S : Set ℕ` (matching Section 11.7 and `thm:intromarkov`). -/
noncomputable def jumpSeminorm2On {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (ν : Measure X) (v : ℕ → X → E) (S : Set ℕ) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam),
    ENNReal.ofReal lam *
      (∫⁻ x, ((jumpCountOn (fun n => v n x) S lam : ℕ∞) : ℝ≥0∞) ∂ν) ^ (1 / 2 : ℝ)

/-- `L^2` jump seminorm `J_2(v)` over all `n ≥ 0`. -/
noncomputable def jumpSeminorm2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (ν : Measure X) (v : ℕ → X → E) : ℝ≥0∞ :=
  jumpSeminorm2On ν v Set.univ

/-- Spatial-norm `r`-variation `sup_{1 ≤ N_0 < ... < N_J} (∑_j ‖A_{N_j} - A_{N_{j-1}}‖_{L^u}^r)^(1/r)`,
matching `thm:intronorm` and `BA:Theorem 1`. -/
noncomputable def normRVariation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u_exp : ℝ≥0∞) (r : ℝ) (A : ℕ → X → ℂ) : ℝ≥0∞ :=
  ⨆ (J : ℕ) (c : IncChain {n : ℕ | 1 ≤ n} J),
    (∑ j : Fin J,
      (eLpNorm (fun x => A (c.idx j.succ) x - A (c.idx j.castSucc) x) u_exp μ) ^ r) ^ (1 / r)

end JumpsAndVariation

end JumpsMultipleErgodic
