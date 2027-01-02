-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

/-!
# Markov operator definitions and published inputs for Section 11 (CT)

Defines:
- `L2Space X ν := Lp ℂ 2 ν`
- `MarkovOp ν`: a bounded linear operator on `L2Space X ν` induced by a `ν`-preserving
  Markov probability kernel `κ : ProbabilityTheory.Kernel X X`.
- Products `opProd A n = A 0 ⋯ A (n - 1)`, lazy steps `lazyStep ε A = (1 - ε) I + ε A`.
- Form seminorms `formDefectSq A f = ‖f‖^2 - ‖A f‖^2` and `dirichletForm A g = Re ⟪(1 - A) g, g⟫`.
- Digit-sum operators and energy for `CT:Theorem 4–6`.
- Explicitly typed published external inputs (never axioms):
  * `RotaInput` (Rota 1962, `\cite{Rota}`, inhomogeneous reverse martingale dilation)
  * `MartingaleMaxVarInput` (Doob 1953 `L^2` maximal inequality + Lépingle 1976 /
    Zorin-Kranich 2020 `\cite[Theorem 1.1]{ZorinVariation}` `r`-variation inequality).
-/

namespace JumpsMultipleErgodic.Markov

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

universe u

abbrev L2Space (X : Type*) [MeasurableSpace X] (ν : Measure X) :=
  Lp ℂ 2 ν

/-- A Markov operator on `L^2(X, ν)` induced by a probability kernel `κ` preserving `ν`.
Matches the setup of `thm:intromarkov` and Section 11 (`CT:Section 0`). -/
structure MarkovOp {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] where
  kernel : Kernel X X
  isMarkov : IsMarkovKernel kernel
  preserves : ν.bind kernel = ν
  op : L2Space X ν →L[ℂ] L2Space X ν
  op_norm_le : ‖op‖ ≤ 1
  op_ae_eq : ∀ f : L2Space X ν,
    (op f : X → ℂ) =ᵐ[ν] fun x => ∫ y, (f : X → ℂ) y ∂(kernel x)

/-- Product `P_n = A_0 * A_1 * ... * A_{n-1}` with `P_0 = 1`.
For commuting `A_j`, this matches `P_0 = I`, `P_n = A_1 ⋯ A_n` in Section 11. -/
def opProd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℕ → H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => 1
  | n + 1 => opProd A n * A n

/-- Lazy step `B = (1 - ε) I + ε A` for `ε ∈ ℝ`. -/
def lazyStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ε : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 - ε : ℝ) : ℂ) • (1 : H →L[ℂ] H) + (ε : ℂ) • A

/-- Squared contraction defect `d_A(f)^2 = ‖f‖^2 - ‖A f‖^2`. -/
def formDefectSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (f : H) : ℝ :=
  ‖f‖ ^ 2 - ‖A f‖ ^ 2

/-- Dirichlet form `e_A(g) = Re ⟪(1 - A) g, g⟫_ℂ`. -/
def dirichletForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (g : H) : ℝ :=
  RCLike.re ⟪(1 - A) g, g⟫_ℂ

/-- Spectral condition `σ(A) ⊆ [-1 + δ, 1]` for a self-adjoint operator on a Hilbert space. -/
def SpectrumInIcc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (δ : ℝ) : Prop :=
  IsSelfAdjoint A ∧ spectrum ℝ A ⊆ Set.Icc (-1 + δ) 1

/-- Form bound `|⟪(1 - A) f, g⟫| ≤ C * √(d_A(f)^2) * √(e_A(g))` from `CT:Theorem 2`. -/
def SatisfiesFormBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (C : ℝ) : Prop :=
  ∀ f g : H, ‖⟪(1 - A) f, g⟫_ℂ‖ ≤ C * Real.sqrt (formDefectSq A f) * Real.sqrt (dirichletForm A g)

/-- Uniform spectral angle condition `|1 - z| ≤ K (1 - |z|)` on `σ(A)` for a normal operator
from `CT:Theorem 2` (`CT:eq:normalangle`). -/
def NormalAngleCondition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (K : ℝ) : Prop :=
  IsStarNormal A ∧ ∀ z ∈ spectrum ℂ A, ‖(1 : ℂ) - z‖ ≤ K * (1 - ‖z‖)

/-- Numerical range `W(A) = { ⟪A f, f⟫ | ‖f‖ = 1 }` (`CT:Section 4`). -/
def numericalRange {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | ∃ f : H, ‖f‖ = 1 ∧ ⟪A f, f⟫_ℂ = z}

/-- Finite-horizon inhomogeneous reverse-martingale dilation of Markov operators `B_0, ..., B_{N-1}`
on `(X, ν)` (Rota 1962, `\cite{Rota}`).

Captures the path space `(Ω, ℙ)` with coordinate projection `X0 : Ω → X` of law `ν`,
isometric lift `J : L^2(ν) → L^2(ℙ)` (`Jg = g ∘ X0`), conditional expectation `J^*` at `X0`,
and reverse filtration conditional expectations `E_0, ..., E_N` on `L^2(ℙ)`. -/
structure RotaPathDilation {X : Type u} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (N : ℕ) (B : Fin N → L2Space X ν →L[ℂ] L2Space X ν) where
  Ω : Type u
  instMeas : MeasurableSpace Ω
  ℙ : Measure Ω
  instProb : IsProbabilityMeasure ℙ
  X0 : Ω → X
  X0_mp : MeasurePreserving X0 ℙ ν
  J : L2Space X ν →L[ℂ] L2Space Ω ℙ
  E : Fin (N + 1) → L2Space Ω ℙ →L[ℂ] L2Space Ω ℙ
  ℱ : Fin (N + 1) → MeasurableSpace Ω
  ℱ_le : ∀ n, ℱ n ≤ instMeas
  ℱ_antitone : Antitone ℱ
  E_condExp : ∀ (n : Fin (N + 1)) (Z : L2Space Ω ℙ),
    (E n Z : Ω → ℂ) =ᵐ[ℙ] ℙ[(Z : Ω → ℂ) | ℱ n]
  J_isometry : ∀ g, ‖J g‖ = ‖g‖
  J_ae_eq : ∀ g : L2Space X ν, (J g : Ω → ℂ) =ᵐ[ℙ] fun ω => (g : X → ℂ) (X0 ω)
  E_selfAdjoint : ∀ n, IsSelfAdjoint (E n)
  E_idempotent : ∀ n, E n * E n = E n
  E_nested : ∀ {m n : Fin (N + 1)}, m ≤ n → E m * E n = E n ∧ E n * E m = E n
  E_zero_J : ∀ g, E 0 (J g) = J g
  /-- Conditional Jensen for `L^1` pairings with `X0`-measurable nonnegative weights:
  `∫ x, w x * ‖(J^* Z) x‖ ∂ν ≤ ∫ ω, w (X0 ω) * ‖Z ω‖ ∂ℙ`. -/
  jensen_l1 : ∀ (Z : L2Space Ω ℙ) (w : X → ℝ≥0∞), Measurable w →
    ∫⁻ x, w x * ENNReal.ofReal ‖(ContinuousLinearMap.adjoint J Z : X → ℂ) x‖ ∂ν
      ≤ ∫⁻ ω, w (X0 ω) * ENNReal.ofReal ‖(Z : Ω → ℂ) ω‖ ∂ℙ
  /-- Conditional Jensen for supremum norm under `J^*`. -/
  jensen_sup : ∀ (Z : Fin (N + 1) → L2Space Ω ℙ),
    (∫⁻ x, (⨆ n : Fin (N + 1), ENNReal.ofReal ‖(ContinuousLinearMap.adjoint J (Z n) : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ ω, (⨆ n : Fin (N + 1), ENNReal.ofReal ‖(Z n : Ω → ℂ) ω‖) ^ (2 : ℝ) ∂ℙ) ^ (1 / 2 : ℝ)
  /-- Conditional Jensen for `r`-variation (`r ≥ 1`) under `J^*`. -/
  jensen_rVar : ∀ (r : ℝ), 1 ≤ r → ∀ (Z : Fin (N + 1) → L2Space Ω ℙ),
    (∫⁻ x, (rVariationFin r (fun n => if h : n ≤ N then (ContinuousLinearMap.adjoint J (Z ⟨n, Nat.lt_succ_of_le h⟩) : X → ℂ) x else 0) N) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ ω, (rVariationFin r (fun n => if h : n ≤ N then (Z ⟨n, Nat.lt_succ_of_le h⟩ : Ω → ℂ) ω else 0) N) ^ (2 : ℝ) ∂ℙ) ^ (1 / 2 : ℝ)

attribute [instance] RotaPathDilation.instMeas RotaPathDilation.instProb

/-- Reversible Rota identity `J^* E_n J = ∏_{j<n} B_j^2` when `B_j` are commuting self-adjoint
Markov operators (`CT:eq:lazyprojection`). -/
def ReversibleRotaIdentity {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N : ℕ} {B : Fin N → L2Space X ν →L[ℂ] L2Space X ν}
    (D : RotaPathDilation ν N B) : Prop :=
  ∀ n : Fin (N + 1),
    (ContinuousLinearMap.adjoint D.J).comp ((D.E n).comp D.J) =
      opProd (fun j => if h : j < N then B ⟨j, h⟩ * B ⟨j, h⟩ else 1) n.1

/-- Nonreversible Rota Markov-step realization (`CT:Section 3`, `W_j g = g(X_{j-1}) - (B_j^* g)(X_j)`):
for each step `j`, there is a bounded linear map `W_j : L^2(ν) → range(E_j - E_{j+1})` with
`‖W_j g‖^2 = ‖g‖^2 - ‖B_j^* g‖^2`, and any `Z_j ∈ closure(range W_j)` with
`⟪Z_j, W_j g⟫ = ⟪u, g⟫` for all `g` satisfies `J^* Z_j = B_0 ⋯ B_{j-1} u`. -/
structure NonreversibleRotaSteps {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N : ℕ} {B : Fin N → L2Space X ν →L[ℂ] L2Space X ν}
    (D : RotaPathDilation ν N B) where
  W : Fin N → L2Space X ν →L[ℂ] L2Space D.Ω D.ℙ
  W_in_diff : ∀ (j : Fin N) (g : L2Space X ν),
    (D.E j.castSucc - D.E j.succ) (W j g) = W j g
  W_norm_sq : ∀ (j : Fin N) (g : L2Space X ν),
    ‖W j g‖ ^ 2 = ‖g‖ ^ 2 - ‖ContinuousLinearMap.adjoint (B j) g‖ ^ 2
  Jstar_of_inner : ∀ (j : Fin N) (Z : L2Space D.Ω D.ℙ) (u : L2Space X ν),
    Z ∈ (LinearMap.range (W j).toLinearMap).topologicalClosure →
    (∀ g : L2Space X ν, ⟪Z, W j g⟫_ℂ = ⟪u, g⟫_ℂ) →
    ContinuousLinearMap.adjoint D.J Z =
      opProd (fun l => if h : l < N then B ⟨l, h⟩ else 1) j.1 u

/-- Cited published input: Rota's inhomogeneous Markov path dilation (`\cite{Rota}`). -/
structure RotaInput {X : Type u} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] where
  dilate : ∀ (N : ℕ) (B : Fin N → MarkovOp ν),
    RotaPathDilation ν N (fun j => (B j).op)
  reversible_id : ∀ (N : ℕ) (B : Fin N → MarkovOp ν),
    (∀ j, IsSelfAdjoint (B j).op) →
    (∀ i j, (B i).op * (B j).op = (B j).op * (B i).op) →
    ReversibleRotaIdentity (dilate N B)
  nonreversible_steps : ∀ (N : ℕ) (B : Fin N → MarkovOp ν),
    NonreversibleRotaSteps (dilate N B)

/-- Cited published input: Doob's `L^2` maximal inequality (1953) and Lépingle's `r`-variation
inequality (`\cite{Lepingle}`, `\cite[Theorem 1.1, weight one]{ZorinVariation}`) for finite
reverse `L^2` martingales `(E_n Z)_{n=0}^N`.

Note: Bourgain's martingale jump bound `J_2(M) ≤ 2 ‖M_N‖_2` is NOT assumed here as an input;
it is proved directly from stopping times and orthogonality in `Proofs/MarkovJumps.lean`,
matching Section 11.7 (`CT:Theorem 7`). -/
structure MartingaleMaxVarInput where
  C_lep : ℝ
  hC_lep : 0 < C_lep
  /-- Doob's `L^2` maximal inequality for a finite reverse martingale `(E_n Z)_{n=0}^N`. -/
  doob_l2 : ∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (N : ℕ) (E : Fin (N + 1) → L2Space Ω ℙ →L[ℂ] L2Space Ω ℙ)
    (_hsa : ∀ n, IsSelfAdjoint (E n)) (_hidem : ∀ n, E n * E n = E n)
    (_hnest : ∀ {m n}, m ≤ n → E m * E n = E n ∧ E n * E m = E n)
    (Z : L2Space Ω ℙ),
    (∫⁻ ω, (⨆ n : Fin (N + 1), ENNReal.ofReal ‖(E n Z : Ω → ℂ) ω‖) ^ (2 : ℝ) ∂ℙ) ^ (1 / 2 : ℝ)
      ≤ 2 * ENNReal.ofReal ‖Z‖
  /-- Lépingle / Zorin-Kranich `L^2` `r`-variation inequality (`r > 2`). -/
  lepingle_l2 : ∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (N : ℕ) (E : Fin (N + 1) → L2Space Ω ℙ →L[ℂ] L2Space Ω ℙ)
    (_hsa : ∀ n, IsSelfAdjoint (E n)) (_hidem : ∀ n, E n * E n = E n)
    (_hnest : ∀ {m n}, m ≤ n → E m * E n = E n ∧ E n * E m = E n)
    (r : ℝ) (_hr : 2 < r) (Z : L2Space Ω ℙ),
    (∫⁻ ω, (rVariationFin r (fun n => if h : n ≤ N then (E ⟨n, Nat.lt_succ_of_le h⟩ Z : Ω → ℂ) ω else 0) N) ^ (2 : ℝ) ∂ℙ) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (C_lep * Real.sqrt (r / (r - 2)) * ‖Z‖)

end

end JumpsMultipleErgodic.Markov
