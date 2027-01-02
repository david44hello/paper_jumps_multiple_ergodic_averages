-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Common
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Finite box-norm definitions for Section 8 (BE) and `thm:introbox`

Defines:
- Invertible integer power `autoPow T h` for `T : X ≃ᵐ X`, `h : ℤ`.
- Multiplicative difference `mulDiff D h g x = g x * star (g (D^h x))` and
  iterated difference `iteratedMulDiff Ds h g`.
- Finite box norm `Γ_L(g)` (`eq:introbox` and `BE:Section 6`) with independent triangular weights.
- Asymmetric box norm `β_L(g)` (`BE:eq:cubedef`, `BE:Section 4`).
- Direction lists `boxDirs T i` (`T_i` and `T_i T_j⁻¹` for `j ≠ i`) and two-box product
  `P_r = Γ_{1,r}^2 * Γ_{2,r}^2`.
-/

namespace JumpsMultipleErgodic.BoxNorm

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal

section AutoPow

variable {X : Type*} [MeasurableSpace X]

/-- Integer power `T^h` of a measurable equivalence `T : X ≃ᵐ X`. -/
def autoPow (T : X ≃ᵐ X) : ℤ → (X ≃ᵐ X)
  | Int.ofNat n => (List.replicate n T).foldl MeasurableEquiv.trans (MeasurableEquiv.refl X)
  | Int.negSucc n =>
      (List.replicate (n + 1) T.symm).foldl MeasurableEquiv.trans (MeasurableEquiv.refl X)

/-- Multiplicative difference `(Δ_D^h g)(x) = g(x) * conj(g(D^h x))`. -/
def mulDiff (D : X ≃ᵐ X) (h : ℤ) (g : X → ℂ) (x : X) : ℂ :=
  g x * star (g (autoPow D h x))

/-- Iterated multiplicative difference `Δ_{D_0}^{h_0} ⋯ Δ_{D_{k-1}}^{h_{k-1}} g`. -/
def iteratedMulDiff : ∀ {k : ℕ}, (Fin k → X ≃ᵐ X) → (Fin k → ℤ) → (X → ℂ) → (X → ℂ)
  | 0, _, _, g => g
  | _ + 1, Ds, h, g =>
      mulDiff (Ds 0) (h 0) (iteratedMulDiff (fun j => Ds j.succ) (fun j => h j.succ) g)

/-- The `k` directions for slot `i` in `eq:introbox`:
at index `i`, `T i`; at index `j ≠ i`, `T i ∘ (T j)⁻¹`. -/
def boxDirs {k : ℕ} (T : Fin k → X ≃ᵐ X) (i : Fin k) : Fin k → X ≃ᵐ X :=
  fun j => if j = i then T i else (T j).symm.trans (T i)

/-- The finite support box `(-L, L)^k` in `ℤ^k` where all triangular weights `(1 - |h_j|/L)_+`
are strictly positive. -/
def intCube (k L : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun _ : Fin k => Finset.Ioo (-(L : ℤ)) (L : ℤ))

/-- Triangular weight `(1 - |h| / L)_+` for `h : ℤ` and `L : ℕ`. -/
noncomputable def triWeight (L : ℕ) (h : ℤ) : ℝ :=
  max 0 (1 - |(h : ℝ)| / (L : ℝ))

/-- The `2^k`-th power of the finite box norm `Γ_L(g)^{2^k}` in equation `(eq:introbox)`:
`L^{-k} ∑_{h ∈ (-L, L)^k} (∏_j (1 - |h_j|/L)_+) Re ∫_X Δ_{D_1}^{h_1} ⋯ Δ_{D_k}^{h_k} g dμ`. -/
noncomputable def gammaBoxPow {k : ℕ} (μ : Measure X)
    (Ds : Fin k → X ≃ᵐ X) (L : ℕ) (g : X → ℂ) : ℝ :=
  if L = 0 then 0
  else
    ((L : ℝ) ^ k)⁻¹ *
      ∑ h ∈ intCube k L,
        (∏ j : Fin k, triWeight L (h j)) *
          RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ)

/-- The finite box norm `Γ_L(g) ≥ 0` (`eq:introbox`). -/
noncomputable def gammaBox {k : ℕ} (μ : Measure X)
    (Ds : Fin k → X ≃ᵐ X) (L : ℕ) (g : X → ℂ) : ℝ :=
  (max 0 (gammaBoxPow μ Ds L g)) ^ ((1 : ℝ) / ((2 : ℝ) ^ k))

/-- The asymmetric finite box power `β_L(g)^{2^k}` in equation `(BE:eq:cubedef)` for `k ≥ 2`:
`L^{-k} ∑_{d, h} (1 - |d|/L)_+ (1 - (∑_l |h_l|)/L)_+ Re ∫ Δ_{D_0}^d Δ_{D_1}^{h_1} ⋯ Δ_{D_{k-1}}^{h_{k-1}} g dμ`. -/
noncomputable def betaBoxPow {k : ℕ} (hk : 1 ≤ k) (μ : Measure X)
    (Ds : Fin k → X ≃ᵐ X) (L : ℕ) (g : X → ℂ) : ℝ :=
  if L = 0 then 0
  else
    ((L : ℝ) ^ k)⁻¹ *
      ∑ h ∈ intCube k L,
        triWeight L (h ⟨0, hk⟩) *
        max 0 (1 - (∑ j : Fin k, if j.1 = 0 then (0 : ℝ) else |(h j : ℝ)|) / (L : ℝ)) *
          RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ)

/-- The asymmetric finite box norm `β_L(g) ≥ 0` (`BE:eq:cubedef`). -/
noncomputable def betaBox {k : ℕ} (hk : 1 ≤ k) (μ : Measure X)
    (Ds : Fin k → X ≃ᵐ X) (L : ℕ) (g : X → ℂ) : ℝ :=
  (max 0 (betaBoxPow hk μ Ds L g)) ^ ((1 : ℝ) / ((2 : ℝ) ^ k))

/-- Two-box product `P_r = Γ_{1,r}^2 * Γ_{2,r}^2` for `k ≥ 2` maps `T` and observations `f₁, f₂`. -/
noncomputable def twoBoxProd {k : ℕ} (hk : 2 ≤ k) (μ : Measure X)
    (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ) (r : ℕ) : ℝ :=
  gammaBox μ (boxDirs T ⟨0, by omega⟩) r (f ⟨0, by omega⟩) ^ 2 *
  gammaBox μ (boxDirs T ⟨1, by omega⟩) r (f ⟨1, by omega⟩) ^ 2

/-- Finite-cube box norm `‖F‖_□^{2^k}` on independent uniform coordinates `Fin r`
for a function `F : (Fin k → Fin r) → ℂ`, used in the two-faces inequality `BE:eq:twofaces`. -/
noncomputable def finiteCubeBoxPow {k r : ℕ} (F : (Fin k → Fin r) → ℂ) : ℝ :=
  if r = 0 then 0
  else
    ((r : ℝ) ^ (2 * k))⁻¹ *
      ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
        RCLike.re (∏ ω : Fin k → Bool,
          let pt : Fin k → Fin r := fun j => if ω j then a1 j else a0 j
          if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then F pt else star (F pt))

end AutoPow

end JumpsMultipleErgodic.BoxNorm
