-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Markov
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# Section 11.4 (`CT:Theorem 3` = `CT:thm:rangeexample`): Numerical ranges alone allow oscillation

Proves:
- `nilpotent_numericalRange_le_half`: for a contraction `N` with `N^2 = 0`, `‖⟪N v, v⟫‖ ≤ ‖v‖^2 / 2` (`L6961-L6964`).
- `proj_plus_nilpotent_numericalRange`: for a contraction `A` with orthogonal projection `P = A^2`
  commuting with `A` (`A P = P`, `P A = P`), `W(A) ⊆ conv({1} ∪ {z | ‖z‖ ≤ 1/2})` and `σ(A) ⊆ {0, 1}`.
- `conv_hull_angle_bound`: every `z ∈ conv({1} ∪ {w | ‖w‖ ≤ 1/2})` satisfies `‖1 - z‖ ≤ 3 (1 - ‖z‖)` (`L6965-L6967`).
- `no_weak_maximal_of_oscillation`: if for every `η > 0` there is an event `B` with `0 < ν(B) < η`
  and `limsup_n P_n 1_B = 1` a.e., then no weak-type `(p, p)` maximal inequality holds for any `1 ≤ p < ∞` (`L7007-L7009`).
-/

namespace JumpsMultipleErgodic.MarkovCounterex

open MeasureTheory ProbabilityTheory Finset Filter Topology JumpsMultipleErgodic.Markov
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-- If `N` is a contraction (`‖N‖ ≤ 1`) with `N^2 = 0` on a Hilbert space `H`, then
`‖⟪N v, v⟫_ℂ‖ ≤ ‖v‖ ^ 2 / 2` for every `v : H` (`L6961-L6964`). -/
theorem nilpotent_numericalRange_le_half {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : H →L[ℂ] H} (hN : ‖N‖ ≤ 1) (hN2 : N * N = 0) (v : H) :
    ‖⟪N v, v⟫_ℂ‖ ≤ ‖v‖ ^ 2 / 2 := by
  let K : Submodule ℂ H := LinearMap.ker N.toLinearMap
  haveI : CompleteSpace K := (ContinuousLinearMap.isClosed_ker N).completeSpace_coe
  let v0 : H := K.starProjection v
  let v1 : H := v - v0
  have hv_eq : v = v0 + v1 := by dsimp only [v1]; abel
  have hv0_ker : N v0 = 0 := Submodule.starProjection_apply_mem K v
  have hNv_ker : N v1 ∈ K := by
    change N (N v1) = 0
    have h0 : (N * N) v1 = 0 := by rw [hN2]; simp
    exact h0
  have hv1_orth : v1 ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have horth_01 : ⟪v0, v1⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal K v1).mp hv1_orth v0 (Submodule.starProjection_apply_mem K v)
  have horth_Nv1_v1 : ⟪N v1, v1⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal K v1).mp hv1_orth (N v1) hNv_ker
  have hpyth : ‖v‖ ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by
    rw [hv_eq, @norm_add_sq ℂ H, horth_01]
    simp
  have hinner : ⟪N v, v⟫_ℂ = ⟪N v1, v0⟫_ℂ := by
    rw [hv_eq, map_add, hv0_ker, zero_add, inner_add_right, horth_Nv1_v1, add_zero]
  rw [hinner]
  have hcs : ‖⟪N v1, v0⟫_ℂ‖ ≤ ‖N v1‖ * ‖v0‖ := norm_inner_le_norm _ _
  have hNv1 : ‖N v1‖ ≤ ‖v1‖ := (N.le_opNorm v1).trans (mul_le_of_le_one_left (norm_nonneg _) hN)
  have hprod : ‖v1‖ * ‖v0‖ ≤ (‖v0‖ ^ 2 + ‖v1‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖v0‖ - ‖v1‖)]
  calc ‖⟪N v1, v0⟫_ℂ‖ ≤ ‖N v1‖ * ‖v0‖ := hcs
    _ ≤ ‖v1‖ * ‖v0‖ := by gcongr
    _ ≤ (‖v0‖ ^ 2 + ‖v1‖ ^ 2) / 2 := hprod
    _ = ‖v‖ ^ 2 / 2 := by rw [hpyth]

/-- Every point `z ∈ convexHull ℝ ({1} ∪ {w : ℂ | ‖w‖ ≤ 1 / 2})` satisfies
`‖1 - z‖ ≤ 3 * (1 - ‖z‖)` (`L6965-L6967`). -/
theorem conv_hull_angle_bound {z : ℂ}
    (hz : z ∈ convexHull ℝ ({(1 : ℂ)} ∪ {w : ℂ | ‖w‖ ≤ 1 / 2})) :
    ‖(1 : ℂ) - z‖ ≤ 3 * (1 - ‖z‖) := by
  have hconv : Convex ℝ {z : ℂ | ‖(1 : ℂ) - z‖ ≤ 3 * (1 - ‖z‖)} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have h1 : (1 : ℂ) - (a • x + b • y) = a • ((1 : ℂ) - x) + b • ((1 : ℂ) - y) := by
      simp only [Complex.real_smul]
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -hab'
    have hnorm1 : ‖(1 : ℂ) - (a • x + b • y)‖ ≤ a * ‖(1 : ℂ) - x‖ + b * ‖(1 : ℂ) - y‖ := by
      rw [h1]
      calc ‖a • ((1 : ℂ) - x) + b • ((1 : ℂ) - y)‖
          ≤ ‖a • ((1 : ℂ) - x)‖ + ‖b • ((1 : ℂ) - y)‖ := norm_add_le _ _
        _ = a * ‖(1 : ℂ) - x‖ + b * ‖(1 : ℂ) - y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hnorm2 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  have hsub : ({(1 : ℂ)} ∪ {w : ℂ | ‖w‖ ≤ 1 / 2}) ⊆ {z : ℂ | ‖(1 : ℂ) - z‖ ≤ 3 * (1 - ‖z‖)} := by
    rintro w (rfl | hw)
    · simp
    · simp only [Set.mem_setOf_eq] at hw ⊢
      have htri : ‖(1 : ℂ) - w‖ ≤ 1 + ‖w‖ := by
        simpa using norm_sub_le (1 : ℂ) w
      linarith
  exact convexHull_min hsub hconv hz

/-- Operator inclusion of `CT:Theorem 3` (`L6958-L6965`):
if `A` is a contraction on `H` and `P = A^2` is an orthogonal projection (`P^* = P`, `P^2 = P`)
with `A * P = P` and `P * A = P`, then:
1. `numericalRange A ⊆ convexHull ℝ ({1} ∪ {w | ‖w‖ ≤ 1 / 2})`
2. `spectrum ℂ A ⊆ {0, 1}`. -/
theorem proj_plus_nilpotent_numericalRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A P : H →L[ℂ] H}
    (hA : ‖A‖ ≤ 1) (hP_eq : A * A = P) (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P)
    (hAP : A * P = P) (hPA : P * A = P) :
    numericalRange A ⊆ convexHull ℝ ({(1 : ℂ)} ∪ {w : ℂ | ‖w‖ ≤ 1 / 2}) ∧
    spectrum ℂ A ⊆ {(0 : ℂ), 1} := by
  constructor
  · rintro z ⟨v, hv, rfl⟩
    let Q : H →L[ℂ] H := 1 - P
    let N : H →L[ℂ] H := A * Q
    have hQ_sa : IsSelfAdjoint Q := IsSelfAdjoint.sub (IsSelfAdjoint.one _) hP_sa
    have hQ_idem : Q * Q = Q := by
      dsimp only [Q]
      rw [mul_sub, mul_one, sub_mul, one_mul, hP_idem, sub_self, sub_zero]
    have hPQ : P * Q = 0 := by dsimp only [Q]; rw [mul_sub, mul_one, hP_idem, sub_self]
    have hQP : Q * P = 0 := by dsimp only [Q]; rw [sub_mul, one_mul, hP_idem, sub_self]
    have hAQ_eq : Q * A = N := by
      dsimp only [N, Q]
      rw [sub_mul, mul_sub, one_mul, mul_one, hPA, hAP]
    have hN2 : N * N = 0 := by
      dsimp only [N]
      calc A * Q * (A * Q) = A * (Q * A) * Q := by noncomm_ring
        _ = A * (A * Q) * Q := by rw [hAQ_eq]
        _ = (A * A) * (Q * Q) := by noncomm_ring
        _ = P * Q := by rw [hP_eq, hQ_idem]
        _ = 0 := hPQ
    have hQ_norm : ‖Q‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      have hpyth : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 := by
        have hx : x = P x + Q x := by simp [Q]
        have horth : ⟪P x, Q x⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right]
          have hadj : ContinuousLinearMap.adjoint P = P := hP_sa
          rw [hadj]
          change ⟪x, (P * Q) x⟫_ℂ = 0
          rw [hPQ]; simp
        conv_lhs => rw [hx]
        rw [@norm_add_sq ℂ H, horth]
        simp
      nlinarith [sq_nonneg ‖P x‖, norm_nonneg (Q x), norm_nonneg x]
    have hN_norm : ‖N‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le A Q).trans (by nlinarith [norm_nonneg Q])
    have hpyth : ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 = 1 := by
      have hv_split : v = P v + Q v := by simp [Q]
      have horth : ⟪P v, Q v⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        have hadj : ContinuousLinearMap.adjoint P = P := hP_sa
        rw [hadj]
        change ⟪v, (P * Q) v⟫_ℂ = 0
        rw [hPQ]; simp
      have h1 : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 := by
        conv_lhs => rw [hv_split]
        rw [@norm_add_sq ℂ H, horth]
        simp
      rw [hv] at h1
      linarith
    have hinner : ⟪A v, v⟫_ℂ = ((‖P v‖ ^ 2 : ℝ) : ℂ) + ⟪N (Q v), Q v⟫_ℂ := by
      have hv_split : v = P v + Q v := by simp [Q]
      have hAPv : A (P v) = P v := by change (A * P) v = P v; rw [hAP]
      have hAQv : A (Q v) = N (Q v) := by
        change (A * Q) v = (N * Q) v
        have : N * Q = A * Q := by dsimp only [N]; rw [mul_assoc, hQ_idem]
        rw [this]
      have horth1 : ⟪P v, Q v⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        have hadj : ContinuousLinearMap.adjoint P = P := hP_sa
        rw [hadj]
        change ⟪v, (P * Q) v⟫_ℂ = 0
        rw [hPQ]; simp
      have horth2 : ⟪N (Q v), P v⟫_ℂ = 0 := by
        have h1 : N (Q v) = Q (A (Q v)) := by
          change (N * Q) v = (Q * A * Q) v
          rw [hAQ_eq]
        rw [h1, ← ContinuousLinearMap.adjoint_inner_right]
        have hadj : ContinuousLinearMap.adjoint Q = Q := hQ_sa
        rw [hadj]
        change ⟪(A * Q) v, (Q * P) v⟫_ℂ = 0
        rw [hQP]; simp
      conv_lhs => rw [hv_split, map_add, hAPv, hAQv]
      rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2,
        inner_self_eq_norm_sq_to_K]
      simp
    rw [hinner]
    by_cases hq0 : ‖Q v‖ = 0
    · have hQv0 : Q v = 0 := norm_eq_zero.mp hq0
      have hP1 : ‖P v‖ ^ 2 = 1 := by rw [hq0] at hpyth; linarith
      rw [hQv0, map_zero, inner_zero_left, add_zero, hP1]
      exact subset_convexHull ℝ _ (Or.inl rfl)
    · set t : ℝ := ‖Q v‖ ^ 2
      have ht_pos : 0 < t := sq_pos_of_ne_zero hq0
      have h1mt : 1 - t = ‖P v‖ ^ 2 := by dsimp only [t]; linarith
      have h1mt_nn : 0 ≤ 1 - t := by rw [h1mt]; positivity
      let w : ℂ := ((t⁻¹ : ℝ) : ℂ) * ⟪N (Q v), Q v⟫_ℂ
      have hw_norm : ‖w‖ ≤ 1 / 2 := by
        dsimp only [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
        have hle := nilpotent_numericalRange_le_half hN_norm hN2 (Q v)
        calc t⁻¹ * ‖⟪N (Q v), Q v⟫_ℂ‖ ≤ t⁻¹ * (t / 2) := by gcongr
          _ = 1 / 2 := by field_simp
      have hcomb : ((‖P v‖ ^ 2 : ℝ) : ℂ) + ⟪N (Q v), Q v⟫_ℂ = (1 - t) • (1 : ℂ) + t • w := by
        rw [← h1mt]
        dsimp only [w]
        simp only [Complex.real_smul, mul_one]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne', Complex.ofReal_one, one_mul]
      rw [hcomb]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr hw_norm))
        h1mt_nn ht_pos.le (by ring)
  · intro lam hlam
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    obtain ⟨hlam0, hlam1⟩ := hnot
    -- Explicit inverse of (lam • 1 - A): since A^2 = P and A^3 = P = A^2,
    -- (lam - A) * (lam⁻¹ + lam⁻² A + (lam² (lam - 1))⁻¹ P) = 1!
    let B : H →L[ℂ] H :=
      lam⁻¹ • (1 : H →L[ℂ] H) + (lam ^ 2)⁻¹ • A + (lam ^ 2 * (lam - 1))⁻¹ • P
    have hmul_left : (algebraMap ℂ (H →L[ℂ] H) lam - A) * B = 1 := by
      have h1 : lam ≠ 0 := hlam0
      have h2 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
      dsimp only [B]
      rw [Algebra.algebraMap_eq_smul_one]
      have hcalc : (lam • (1 : H →L[ℂ] H) - A) *
          (lam⁻¹ • (1 : H →L[ℂ] H) + (lam ^ 2)⁻¹ • A + (lam ^ 2 * (lam - 1))⁻¹ • P) =
          (lam * lam⁻¹) • (1 : H →L[ℂ] H) +
          (lam * (lam ^ 2)⁻¹ - lam⁻¹) • A +
          (lam * (lam ^ 2 * (lam - 1))⁻¹ - (lam ^ 2)⁻¹ - (lam ^ 2 * (lam - 1))⁻¹) • P := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
          hP_eq, hAP]
        module
      rw [hcalc]
      have c1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ h1
      have c2 : lam * (lam ^ 2)⁻¹ - lam⁻¹ = 0 := by field_simp; ring
      have c3 : lam * (lam ^ 2 * (lam - 1))⁻¹ - (lam ^ 2)⁻¹ - (lam ^ 2 * (lam - 1))⁻¹ = 0 := by
        field_simp; ring
      rw [c1, c2, c3, one_smul, zero_smul, zero_smul, add_zero, add_zero]
    have hmul_right : B * (algebraMap ℂ (H →L[ℂ] H) lam - A) = 1 := by
      have h1 : lam ≠ 0 := hlam0
      have h2 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
      dsimp only [B]
      rw [Algebra.algebraMap_eq_smul_one]
      have hcalc : (lam⁻¹ • (1 : H →L[ℂ] H) + (lam ^ 2)⁻¹ • A + (lam ^ 2 * (lam - 1))⁻¹ • P) *
          (lam • (1 : H →L[ℂ] H) - A) =
          (lam⁻¹ * lam) • (1 : H →L[ℂ] H) +
          ((lam ^ 2)⁻¹ * lam - lam⁻¹) • A +
          ((lam ^ 2 * (lam - 1))⁻¹ * lam - (lam ^ 2)⁻¹ - (lam ^ 2 * (lam - 1))⁻¹) • P := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
          hP_eq, hPA]
        module
      rw [hcalc]
      have c1 : lam⁻¹ * lam = 1 := inv_mul_cancel₀ h1
      have c2 : (lam ^ 2)⁻¹ * lam - lam⁻¹ = 0 := by field_simp; ring
      have c3 : (lam ^ 2 * (lam - 1))⁻¹ * lam - (lam ^ 2)⁻¹ - (lam ^ 2 * (lam - 1))⁻¹ = 0 := by
        field_simp; ring
      rw [c1, c2, c3, one_smul, zero_smul, zero_smul, add_zero, add_zero]
    have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) lam - A) :=
      ⟨⟨algebraMap ℂ (H →L[ℂ] H) lam - A, B, hmul_left, hmul_right⟩, rfl⟩
    exact hlam hunit

/-- If for every `η > 0` there is an event `B` with `0 < ν(B) < η` and `sup_n |P_n 1_B| ≥ 1` a.e.,
then no weak-type `(p, p)` maximal inequality holds for any `1 ≤ p < ∞` (`L7007-L7009`). -/
theorem no_weak_maximal_of_oscillation {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (P : ℕ → (X → ℝ) → (X → ℝ))
    (hosc : ∀ η : ℝ, 0 < η → ∃ B : Set X, MeasurableSet B ∧ 0 < ν B ∧ ν B < ENNReal.ofReal η ∧
      ∀ᵐ x ∂ν, (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|)
    {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Set X), MeasurableSet B →
      ν {x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ p) * ν B := by
  rintro ⟨C, hC, hweak⟩
  have hden : 0 < C * (2 : ℝ) ^ p + 1 := by positivity
  let η : ℝ := 1 / (2 * (C * (2 : ℝ) ^ p + 1))
  have hη : 0 < η := by positivity
  obtain ⟨B, hBm, _, hB_lt, hae⟩ := hosc η hη
  have hmeas_one : ν {x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|} = 1 := by
    have hcompl : ν ({x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|}ᶜ) = 0 :=
      ae_iff.mp hae
    have hge : (1 : ℝ≥0∞) ≤ ν {x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|} := by
      calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
        _ ≤ ν {x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|} +
            ν ({x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|}ᶜ) := by
            rw [← Set.union_compl_self {x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|}]
            exact measure_union_le _ _
        _ = ν {x | (1 / 2 : ℝ) < ⨆ n : ℕ, |P n (B.indicator 1) x|} := by rw [hcompl, add_zero]
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans measure_univ.le) hge
  have hbound := hweak B hBm
  rw [hmeas_one] at hbound
  have hlt : ENNReal.ofReal (C * (2 : ℝ) ^ p) * ν B < 1 := by
    calc ENNReal.ofReal (C * (2 : ℝ) ^ p) * ν B
        ≤ ENNReal.ofReal (C * (2 : ℝ) ^ p) * ENNReal.ofReal η := by gcongr
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ p * η) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ < ENNReal.ofReal 1 := by
          apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
          dsimp only [η]
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
      _ = 1 := ENNReal.ofReal_one
  exact not_lt_of_ge hbound hlt

end

end JumpsMultipleErgodic.MarkovCounterex
