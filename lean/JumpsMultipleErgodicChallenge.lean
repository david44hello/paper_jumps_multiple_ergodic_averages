-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Common
public import JumpsMultipleErgodic.Defs.Markov
public import JumpsMultipleErgodic.Defs.BoxNorm
public import JumpsMultipleErgodic.Defs.Digits
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# Challenge Specification for `JumpsMultipleErgodic` (Version 1)

Mirrors the 22 compared theorems of `JumpsMultipleErgodic` for Comparator / NanoDa verification.
All definitions reside in `JumpsMultipleErgodic/Defs/{Common,Markov,BoxNorm,Digits}.lean`.
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace JumpsMultipleErgodic.BoxTwoFaces

open JumpsMultipleErgodic.BoxNorm

theorem two_faces_inequality {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (D : (Fin k → Fin r) → ℂ)
    (F : Fin k → (Fin k → Fin r) → Fin r → ℂ)
    (hF_indep : ∀ (i : Fin k) (a a' : Fin k → Fin r) (v : Fin r),
      (∀ j ≠ i, a j = a' j) → F i a v = F i a' v)
    (hF_bdd : ∀ (i : Fin k), 2 ≤ i.1 → ∀ a v, ‖F i a v‖ ≤ 1) :
    let F0cube : (Fin k → Fin r) → ℂ := fun b =>
      F ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (fun j => if j.1 = 0 then ⟨0, hr⟩ else b j)
        (b ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩)
    let F1cube : (Fin k → Fin r) → ℂ := fun b =>
      F ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hk⟩ (fun j => if j.1 = 1 then ⟨0, hr⟩ else b j)
        (b ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hk⟩)
    0 ≤ finiteCubeBoxPow F0cube ∧ 0 ≤ finiteCubeBoxPow F1cube ∧
    ‖((r : ℂ) ^ (k + 1))⁻¹ *
        ∑ a : Fin k → Fin r, ∑ v : Fin r, D a * ∏ i : Fin k, F i a v‖
      ≤ Real.sqrt (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖D a‖ ^ 2) *
        (finiteCubeBoxPow F0cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) *
        (finiteCubeBoxPow F1cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) := by
  sorry

theorem gammaBoxPow_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (L : ℕ) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    0 ≤ gammaBoxPow μ Ds L g := by
  sorry

theorem interval_mean_l2_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : Fin k → X ≃ᵐ X) (_hT : CommutingAutomorphisms μ T)
        (f : Fin k → X → ℂ) (_hf_meas : ∀ i, Measurable (f i)) (_hf_bdd : ∀ i x, ‖f i x‖ ≤ 1)
        (s m : ℕ),
        let L : ℕ := 2 ^ m
        Real.sqrt (∫ x, ‖((L : ℂ)⁻¹) * ∑ t ∈ Finset.range L,
            ∏ i : Fin k, f i (autoPow (T i) ((s + t : ℕ) : ℤ) x)‖ ^ 2 ∂μ)
          ≤ C_k * ∑ j ∈ Finset.range (m + 1),
              (((2 : ℝ) ^ j) / (L : ℝ)) * Real.sqrt (twoBoxProd hk μ T f (2 ^ j)) := by
  sorry

theorem be_theorem_6_base {k : ℕ} (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : Fin k → X ≃ᵐ X) (_hT : CommutingAutomorphisms μ T)
        (f : Fin k → X → ℂ) (_hf_meas : ∀ i, Measurable (f i)) (_hf_bdd : ∀ i x, ‖f i x‖ ≤ 1)
        (m : ℕ),
        let M := 2 ^ m
        ∫⁻ x, quadVarStarSq (fun N => multipleErgodicAvgAuto T f N x) {N : ℕ | M ≤ N} ∂μ
          ≤ ENNReal.ofReal C_k *
              ∑' j : ℕ, ENNReal.ofReal
                (min 1 (Real.sqrt ((2 ^ j : ℝ) / (M : ℝ))) * twoBoxProd hk μ T f (2 ^ j)) := by
  sorry

theorem intro_thm_box {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 2 ≤ k) (T : Fin k → X ≃ᵐ X)
    (hT : CommutingAutomorphisms μ T) (f : Fin k → X → ℂ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_bdd : ∀ i x, ‖f i x‖ ≤ 1)
    (hsum : Summable (fun j : ℕ => twoBoxProd hk μ T f (2 ^ j))) :
    ∀ᵐ x ∂μ,
      Tendsto (fun N => multipleErgodicAvgAuto T f N x) atTop (𝓝 0) ∧
      quadVarStar (fun N => multipleErgodicAvgAuto T f N x) {N : ℕ | 1 ≤ N} < ⊤ := by
  sorry

end JumpsMultipleErgodic.BoxTwoFaces

namespace JumpsMultipleErgodic.BoxSymmetric

open JumpsMultipleErgodic.BoxNorm

theorem gammaBox_perm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (σ : Equiv.Perm (Fin k)) (L : ℕ) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    gammaBox μ (Ds ∘ σ) L g = gammaBox μ Ds L g := by
  sorry

theorem gammaBox_inv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (i0 : Fin k) (L : ℕ) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    gammaBox μ (Function.update Ds i0 (Ds i0).symm) L g = gammaBox μ Ds L g := by
  sorry

theorem gammaBox_dyadic_antitone {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    Antitone (fun n : ℕ => gammaBox μ Ds (2 ^ n) g) := by
  sorry

theorem be_theorem_5_equiv {k : ℕ} (hk : 2 ≤ k) :
    ∃ c_k C_k : ℝ, 0 < c_k ∧ 0 < C_k ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (Ds : Fin k → X ≃ᵐ X) (_hD : CommutingAutomorphisms μ Ds)
        (g : X → ℂ) (_hg_meas : Measurable g) (_hg_bdd : ∀ x, ‖g x‖ ≤ 1)
        (L : ℕ) (_hL : 1 ≤ L),
        c_k * gammaBox μ Ds L g ≤ betaBox (Nat.le_trans (Nat.le_of_lt Nat.one_lt_two) hk) μ Ds L g ∧
        betaBox (Nat.le_trans (Nat.le_of_lt Nat.one_lt_two) hk) μ Ds L g ≤ C_k * gammaBox μ Ds L g := by
  sorry

end JumpsMultipleErgodic.BoxSymmetric

namespace JumpsMultipleErgodic.MarkovReversible

open JumpsMultipleErgodic.Markov

universe u

theorem ct_theorem_1 {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν) (M : MartingaleMaxVarInput.{u})
    (A : ℕ → MarkovOp ν) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hspec : ∀ j, SpectrumInIcc (A j).op δ)
    (f : L2Space X ν) :
    let P : ℕ → L2Space X ν := fun n => opProd (fun j => (A j).op) n f
    ((∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 + 12 / δ) * ‖f‖)) ∧
    (∀ r : ℝ, 2 < r →
      (∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((4 * M.C_lep / δ) * Real.sqrt (r / (r - 2)) * ‖f‖)) ∧
    (∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 L)) ∧
    (∃ g : L2Space X ν, Tendsto P atTop (𝓝 g)) := by
  sorry

end JumpsMultipleErgodic.MarkovReversible

namespace JumpsMultipleErgodic.MarkovForm

open JumpsMultipleErgodic.Markov

universe u

theorem ct_theorem_2 {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν) (M : MartingaleMaxVarInput.{u})
    (A : ℕ → MarkovOp ν) {C : ℝ} (hC : 1 ≤ C)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hform : ∀ j, SatisfiesFormBound (A j).op C)
    (f : L2Space X ν) :
    let P : ℕ → L2Space X ν := fun n => opProd (fun j => (A j).op) n f
    ((∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 + 12 * C ^ 2) * ‖f‖)) ∧
    (∀ r : ℝ, 2 < r →
      (∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((4 * M.C_lep * C ^ 2) * Real.sqrt (r / (r - 2)) * ‖f‖)) ∧
    (∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 L)) ∧
    (∃ g : L2Space X ν, Tendsto P atTop (𝓝 g)) := by
  sorry

theorem ct_theorem_2_normal {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν) (M : MartingaleMaxVarInput.{u})
    (A : ℕ → MarkovOp ν) {K : ℝ} (hK : 1 ≤ K)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hang : ∀ j, NormalAngleCondition (A j).op K)
    (f : L2Space X ν) :
    let P : ℕ → L2Space X ν := fun n => opProd (fun j => (A j).op) n f
    ((∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 + 12 * K ^ 2) * ‖f‖)) ∧
    (∀ r : ℝ, 2 < r →
      (∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((4 * M.C_lep * K ^ 2) * Real.sqrt (r / (r - 2)) * ‖f‖)) ∧
    (∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 L)) ∧
    (∃ g : L2Space X ν, Tendsto P atTop (𝓝 g)) := by
  sorry

end JumpsMultipleErgodic.MarkovForm

namespace JumpsMultipleErgodic.MarkovCounterex

open JumpsMultipleErgodic.Markov

theorem proj_plus_nilpotent_numericalRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A P : H →L[ℂ] H}
    (hA : ‖A‖ ≤ 1) (hP_eq : A * A = P) (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P)
    (hAP : A * P = P) (hPA : P * A = P) :
    numericalRange A ⊆ convexHull ℝ ({(1 : ℂ)} ∪ {w : ℂ | ‖w‖ ≤ 1 / 2}) ∧
    spectrum ℂ A ⊆ {(0 : ℂ), 1} := by
  sorry

theorem no_weak_maximal_of_oscillation {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (P : ℕ → (X → ℝ) → (X → ℝ))
    (hosc : ∀ η : ℝ, 0 < η → ∃ B : Set X, MeasurableSet B ∧ 0 < ν B ∧ ν B < ENNReal.ofReal η ∧
      ∀ᵐ x ∂ν, (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|)
    {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Set X), MeasurableSet B →
      ν {x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ p) * ν B := by
  sorry

end JumpsMultipleErgodic.MarkovCounterex

namespace JumpsMultipleErgodic.MarkovDigits

open JumpsMultipleErgodic.Markov JumpsMultipleErgodic.BoxNorm

universe u

theorem dirichletMean_bounds (b : ℕ) (t : ℝ) :
    -(1 / 2 : ℝ) ≤ dirichletMean b t ∧ dirichletMean b t ≤ 1 := by
  sorry

theorem exists_digitStep_markovOp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (S : X ≃ᵐ X) (hS : MeasurePreserving S ν ν) (d b : ℕ) :
    ∃ A : MarkovOp ν,
      SpectrumInIcc A.op (1 / 2) ∧
      ∀ f : L2Space X ν, (A.op f : X → ℂ) =ᵐ[ν] digitAvgFun S d b (f : X → ℂ) := by
  sorry

theorem ct_theorem_4_core {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν) (M : MartingaleMaxVarInput.{u})
    (A : ℕ → MarkovOp ν)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hspec : ∀ s, SpectrumInIcc (A s).op (1 / 2))
    (f : L2Space X ν) :
    let H : ℕ → ℕ → L2Space X ν := fun m n => tailProd (fun s => (A s).op) m n f
    ∃ Hinf : ℕ → L2Space X ν,
      (∀ m, (∀ᵐ x ∂ν, Tendsto (fun n => (H m n : X → ℂ) x) atTop (𝓝 ((Hinf m : X → ℂ) x))) ∧
            Tendsto (fun n => H m n) atTop (𝓝 (Hinf m))) ∧
      (∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun m => (Hinf m : X → ℂ) x) atTop (𝓝 L)) ∧
      (∃ g : L2Space X ν, Tendsto Hinf atTop (𝓝 g)) ∧
      (∀ r : ℝ, 2 < r →
        (⨆ m : ℕ, (∫⁻ x, (rVariationOn r (fun n => (H m n : X → ℂ) x) {n | m ≤ n}) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) +
        (∫⁻ x, (rVariation r (fun m => (Hinf m : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal (16 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖)) ∧
      ((⨆ m : ℕ, jumpSeminorm2On ν (fun n x => (H m n : X → ℂ) x) {n | m ≤ n}) +
        jumpSeminorm2 ν (fun m x => (Hinf m : X → ℂ) x)
          ≤ ENNReal.ofReal (64 * ‖f‖)) := by
  sorry

theorem ct_theorem_5_recurrence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : ℕ → H →L[ℂ] H)
    (hcomm : ∀ i j, B i * B j = B j * B i)
    (F : ℕ → ℕ → H) (m n : ℕ) (hmn : m ≤ n) :
    F m n =
      tailProd B m n (F m m) +
      ∑ s ∈ Finset.Ico m n, tailProd B (s + 1) n (F m (s + 1) - B s (F m s)) := by
  sorry

end JumpsMultipleErgodic.MarkovDigits

namespace JumpsMultipleErgodic.MarkovJumps

open JumpsMultipleErgodic.Markov

universe u

theorem martingale_jump_l2_direct {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N : ℕ} {B : Fin N → L2Space X ν →L[ℂ] L2Space X ν}
    (D : RotaPathDilation ν N B) (Z : L2Space D.Ω D.ℙ) :
    jumpSeminorm2On D.ℙ
        (fun n ω => if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0)
        (Set.Iic N)
      ≤ 2 * ENNReal.ofReal ‖Z‖ := by
  sorry

theorem ct_theorem_7_reversible {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν)
    (A : ℕ → MarkovOp ν) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hspec : ∀ j, SpectrumInIcc (A j).op δ)
    (f : L2Space X ν) :
    jumpSeminorm2 ν (fun n x => (opProd (fun j => (A j).op) n f : X → ℂ) x)
      ≤ ENNReal.ofReal ((16 / δ) * ‖f‖) := by
  sorry

theorem ct_theorem_7_form {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν)
    (A : ℕ → MarkovOp ν) {C : ℝ} (hC : 1 ≤ C)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hform : ∀ j, SatisfiesFormBound (A j).op C)
    (f : L2Space X ν) :
    jumpSeminorm2 ν (fun n x => (opProd (fun j => (A j).op) n f : X → ℂ) x)
      ≤ ENNReal.ofReal ((16 * C ^ 2) * ‖f‖) := by
  sorry

theorem intro_thm_markov {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν) (M : MartingaleMaxVarInput.{u})
    (A : ℕ → MarkovOp ν) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hspec : ∀ j, SpectrumInIcc (A j).op δ)
    (f : L2Space X ν) :
    let P : ℕ → L2Space X ν := fun n => opProd (fun j => (A j).op) n f
    (∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 L)) ∧
    (∃ g : L2Space X ν, Tendsto P atTop (𝓝 g)) ∧
    ((∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 + 12 / δ) * ‖f‖)) ∧
    (jumpSeminorm2 ν (fun n x => (P n : X → ℂ) x) ≤ ENNReal.ofReal ((16 / δ) * ‖f‖)) := by
  sorry

end JumpsMultipleErgodic.MarkovJumps

end
