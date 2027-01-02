-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Markov
public import JumpsMultipleErgodic.Proofs.MarkovReversible
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

@[expose] public section

/-!
# Section 11.2 (`CT:Theorem 2` = `CT:thm:formsteps`): Form bound for nonreversible steps

Proves:
- Normal spectral angle condition `|1 - z| ≤ K (1 - |z|)` implies `SatisfiesFormBound A K`
- Lazy-step splitting `ε = 1 / (4 C^2)`, `B = (1 - ε) I + ε A`, `T = A B⁻¹` is contractive with
  defect bound `d_A(h)^2 ≤ (2 (1 + ε √2 C)^2 / (1 - ε)) (‖h‖^2 - ‖T h‖^2)` (`CT:eq:formdefect`)
- Riesz realization of projected differences `Z_j ∈ closure(range W_j)` with `‖Z‖ ≤ 4 C^2 ‖f‖`
- `CT:Theorem 2` (`ct_theorem_2`):
  * `‖sup_{n ≥ 0} |P_n f|‖_2 ≤ (1 + 12 C^2) ‖f‖_2`
  * `‖V^r(P_n f : n ≥ 0)‖_2 ≤ (4 * M.C_lep * C^2) * √(r / (r - 2)) * ‖f‖_2`
  * Almost everywhere and `L^2` convergence (both form-bound and normal-step versions).
-/

namespace JumpsMultipleErgodic.MarkovForm

open MeasureTheory ProbabilityTheory Finset Filter Topology
  JumpsMultipleErgodic.Markov JumpsMultipleErgodic.MarkovReversible
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

universe u

/-- Scalar inequality for normal steps (`L6828-L6829`):
for `K ≥ 1` and `z : ℂ` with `‖z‖ ≤ 1` and `‖1 - z‖ ≤ K * (1 - ‖z‖)`,
`‖1 - z‖ ^ 2 ≤ K ^ 2 * (1 - ‖z‖ ^ 2) * (1 - z.re)`. -/
theorem normalAngle_scalar_ineq {K : ℝ} (hK : 1 ≤ K) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hang : ‖(1 : ℂ) - z‖ ≤ K * (1 - ‖z‖)) :
    ‖(1 : ℂ) - z‖ ^ 2 ≤ K ^ 2 * (1 - ‖z‖ ^ 2) * (1 - z.re) := by
  have h1 : 0 ≤ 1 - ‖z‖ := by linarith
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h2 : 1 - ‖z‖ ≤ 1 - z.re := by linarith
  have h3 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by
    have : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  have hsq : ‖(1 : ℂ) - z‖ ^ 2 ≤ (K * (1 - ‖z‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hang 2
  have hprod : (1 - ‖z‖) ^ 2 ≤ (1 - ‖z‖ ^ 2) * (1 - z.re) := by nlinarith
  have hK2 : 0 ≤ K ^ 2 := by positivity
  nlinarith

/-- Every commuting normal contraction satisfying `|1 - z| ≤ K (1 - |z|)` on its spectrum
satisfies the form bound `SatisfiesFormBound A K` (`L6828-L6832`). -/
theorem normalAngle_implies_formBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) {K : ℝ} (hK : 1 ≤ K)
    (hang : NormalAngleCondition A K) :
    SatisfiesFormBound A K := by
  haveI : IsStarNormal A := hang.1
  have hspec_norm : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1 := by
    intro z hz
    by_contra hgt
    push_neg at hgt
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hgt; linarith
    have hinv_norm : ‖z⁻¹ • A‖ < 1 := by
      rw [norm_smul, norm_inv]
      have h1 : ‖z‖⁻¹ * ‖A‖ ≤ ‖z‖⁻¹ * 1 := by gcongr
      have h2 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      linarith
    have hu1 : IsUnit ((1 : H →L[ℂ] H) - z⁻¹ • A) := isUnit_one_sub_of_norm_lt_one hinv_norm
    have huz : IsUnit (z • (1 : H →L[ℂ] H)) := by
      refine ⟨⟨z • 1, z⁻¹ • 1, ?_, ?_⟩, rfl⟩
      · apply ContinuousLinearMap.ext; intro x
        change z • (z⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
      · apply ContinuousLinearMap.ext; intro x
        change z⁻¹ • (z • x) = x
        rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
    have hprod : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) := by
      have heq : (z • (1 : H →L[ℂ] H)) * ((1 : H →L[ℂ] H) - z⁻¹ • A) =
          algebraMap ℂ (H →L[ℂ] H) z - A := by
        rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_one, smul_mul_assoc, one_mul,
          smul_smul, mul_inv_cancel₀ hz0, one_smul]
      rw [← heq]
      exact huz.mul hu1
    exact hz hprod
  intro f g
  have hd_nn : 0 ≤ formDefectSq A f := by
    unfold formDefectSq
    have hAf : ‖A f‖ ≤ ‖f‖ := (A.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) hA)
    nlinarith [norm_nonneg (A f), norm_nonneg f]
  have he_nn : 0 ≤ dirichletForm A g := by
    unfold dirichletForm
    change RCLike.re ⟪g - A g, g⟫_ℂ ≥ 0
    rw [inner_sub_left, map_sub, inner_self_eq_norm_sq]
    have hAg : ‖A g‖ ≤ ‖g‖ := (A.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) hA)
    have h1 : RCLike.re ⟪A g, g⟫_ℂ ≤ ‖⟪A g, g⟫_ℂ‖ := RCLike.re_le_norm _
    have h2 : ‖⟪A g, g⟫_ℂ‖ ≤ ‖A g‖ * ‖g‖ := norm_inner_le_norm _ _
    nlinarith [norm_nonneg g]
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      ‖⟪(1 - A) f, g⟫_ℂ‖ ≤
        K * Real.sqrt (formDefectSq A f + ε * ‖f‖ ^ 2) *
          Real.sqrt (dirichletForm A g + ε * ‖g‖ ^ 2) := fun ε hε => by
    let p_r : ℂ → ℝ := fun z => Real.sqrt (max 0 (1 - ‖z‖ ^ 2) + ε)
    let q_r : ℂ → ℝ := fun z => Real.sqrt (max 0 (1 - z.re) + ε)
    let p : ℂ → ℂ := fun z => (p_r z : ℂ)
    let q : ℂ → ℂ := fun z => (q_r z : ℂ)
    let r : ℂ → ℂ := fun z => (1 - z) / (p z * q z)
    have hp_pos : ∀ z : ℂ, 0 < p_r z := fun z =>
      Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) (1 - ‖z‖ ^ 2)])
    have hq_pos : ∀ z : ℂ, 0 < q_r z := fun z =>
      Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) (1 - z.re)])
    have hp_cont : Continuous p :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp ((continuous_const.max (continuous_const.sub (continuous_norm.pow 2))).add continuous_const))
    have hq_cont : Continuous q :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp ((continuous_const.max (continuous_const.sub Complex.continuous_re)).add continuous_const))
    have hr_cont : Continuous r :=
      (continuous_const.sub continuous_id).div (hp_cont.mul hq_cont) fun z =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (hp_pos z).ne')
          (Complex.ofReal_ne_zero.mpr (hq_pos z).ne')
    have hp_sa : IsSelfAdjoint (cfc p A) := by
      change star (cfc p A) = cfc p A
      rw [← cfc_star p A]
      refine cfc_congr fun z _ => ?_
      simp [p]
    have hq_sa : IsSelfAdjoint (cfc q A) := by
      change star (cfc q A) = cfc q A
      rw [← cfc_star q A]
      refine cfc_congr fun z _ => ?_
      simp [q]
    have hprod_1mA : cfc q A * (cfc r A * cfc p A) = 1 - A := by
      rw [← cfc_mul r p A hr_cont.continuousOn hp_cont.continuousOn,
        ← cfc_mul q (fun z => r z * p z) A hq_cont.continuousOn (hr_cont.mul hp_cont).continuousOn]
      have heq : Set.EqOn (fun z => q z * (r z * p z)) (fun z => (1 : ℂ) - z) (spectrum ℂ A) := by
        intro z _
        dsimp only [r]
        have hp0 : p z ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos z).ne'
        have hq0 : q z ≠ 0 := Complex.ofReal_ne_zero.mpr (hq_pos z).ne'
        field_simp
      rw [cfc_congr heq, cfc_sub (f := fun _ : ℂ => (1 : ℂ)) (g := fun z : ℂ => z) (a := A)
          continuousOn_const continuousOn_id, cfc_const (1 : ℂ) A, cfc_id' ℂ A, map_one]
    have hp_sq : cfc p A * cfc p A = ((1 + ε : ℝ) : ℂ) • (1 : H →L[ℂ] H) - star A * A := by
      rw [← cfc_mul p p A hp_cont.continuousOn hp_cont.continuousOn]
      have heq : Set.EqOn (fun z => p z * p z)
          (fun z => ((1 + ε : ℝ) : ℂ) - star z * z) (spectrum ℂ A) := by
        intro z hz
        have hzn : ‖z‖ ≤ 1 := hspec_norm z hz
        have hnn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have hpp : p_r z * p_r z = 1 - ‖z‖ ^ 2 + ε := by
          dsimp only [p_r]
          rw [max_eq_right hnn, Real.mul_self_sqrt (by linarith)]
        have hcz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
        dsimp only [p]
        rw [← Complex.ofReal_mul, hpp, hcz]
        push_cast; ring
      rw [cfc_congr heq,
        cfc_sub (f := fun _ : ℂ => ((1 + ε : ℝ) : ℂ)) (g := fun z : ℂ => star z * z) (a := A)
          continuousOn_const (continuous_star.mul continuous_id).continuousOn,
        cfc_const ((1 + ε : ℝ) : ℂ) A,
        cfc_mul (fun z : ℂ => star z) (fun z : ℂ => z) A continuous_star.continuousOn continuousOn_id,
        cfc_star (fun z : ℂ => z) A, cfc_id' ℂ A, Algebra.algebraMap_eq_smul_one]
    have hq_sq : cfc q A * cfc q A =
        ((1 + ε : ℝ) : ℂ) • (1 : H →L[ℂ] H) - ((1 / 2 : ℝ) : ℂ) • (A + star A) := by
      rw [← cfc_mul q q A hq_cont.continuousOn hq_cont.continuousOn]
      have heq : Set.EqOn (fun z => q z * q z)
          (fun z => ((1 + ε : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * (z + star z)) (spectrum ℂ A) := by
        intro z hz
        have hzn : ‖z‖ ≤ 1 := hspec_norm z hz
        have hnn : 0 ≤ 1 - z.re := by linarith [Complex.re_le_norm z]
        have hqq : q_r z * q_r z = 1 - z.re + ε := by
          dsimp only [q_r]
          rw [max_eq_right hnn, Real.mul_self_sqrt (by linarith)]
        have hre : (z + star z) = (2 : ℂ) * (z.re : ℂ) := by
          rw [RCLike.star_def, Complex.add_conj]; push_cast; rfl
        dsimp only [q]
        rw [← Complex.ofReal_mul, hqq, hre]
        push_cast; ring
      rw [cfc_congr heq,
        cfc_sub (f := fun _ : ℂ => ((1 + ε : ℝ) : ℂ))
          (g := fun z : ℂ => ((1 / 2 : ℝ) : ℂ) * (z + star z)) (a := A)
          continuousOn_const (continuousOn_const.mul (continuous_id.add continuous_star).continuousOn),
        cfc_const ((1 + ε : ℝ) : ℂ) A,
        cfc_const_mul ((1 / 2 : ℝ) : ℂ) (fun z : ℂ => z + star z) A
          (continuous_id.add continuous_star).continuousOn,
        cfc_add (fun z : ℂ => z) (fun z : ℂ => star z) (a := A)
          continuousOn_id continuous_star.continuousOn,
        cfc_star (fun z : ℂ => z) A, cfc_id' ℂ A, Algebra.algebraMap_eq_smul_one]
    have hr_bound : ∀ v : H, ‖cfc r A v‖ ≤ K * ‖v‖ := fun v => by
      have hr_spec : ∀ z ∈ spectrum ℂ A, ‖r z‖ ≤ K := by
        intro z hz
        have hzn : ‖z‖ ≤ 1 := hspec_norm z hz
        have hscal := normalAngle_scalar_ineq hK hzn (hang.2 z hz)
        have hnn1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have hnn2 : 0 ≤ 1 - z.re := by linarith [Complex.re_le_norm z]
        have hp2 : p_r z ^ 2 = 1 - ‖z‖ ^ 2 + ε := by
          dsimp only [p_r]; rw [max_eq_right hnn1, Real.sq_sqrt (by linarith)]
        have hq2 : q_r z ^ 2 = 1 - z.re + ε := by
          dsimp only [q_r]; rw [max_eq_right hnn2, Real.sq_sqrt (by linarith)]
        have hr_norm_sq : ‖r z‖ ^ 2 ≤ K ^ 2 := by
          have hden : 0 < p_r z ^ 2 * q_r z ^ 2 := by positivity
          have hnorm_eq : ‖r z‖ ^ 2 = ‖(1 : ℂ) - z‖ ^ 2 / (p_r z ^ 2 * q_r z ^ 2) := by
            dsimp only [r, p, q]
            rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (hp_pos z).le, Real.norm_of_nonneg (hq_pos z).le,
              div_pow, mul_pow]
          rw [hnorm_eq, div_le_iff₀ hden, hp2, hq2]
          have h1 : (1 - ‖z‖ ^ 2) * (1 - z.re) ≤ (1 - ‖z‖ ^ 2 + ε) * (1 - z.re + ε) := by nlinarith
          have hK2 : 0 ≤ K ^ 2 := by positivity
          nlinarith
        nlinarith [norm_nonneg (r z)]
      have hnorm_le : ‖cfc r A‖ ≤ K := norm_cfc_le (by linarith) hr_spec
      exact ((cfc r A).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v))
    have hp_norm : ‖cfc p A f‖ ^ 2 = formDefectSq A f + ε * ‖f‖ ^ 2 := by
      have h1 : ‖cfc p A f‖ ^ 2 = RCLike.re ⟪(cfc p A * cfc p A) f, f⟫_ℂ := by
        change _ = RCLike.re ⟪cfc p A (cfc p A f), f⟫_ℂ
        have hadj : ContinuousLinearMap.adjoint (cfc p A) = cfc p A := hp_sa
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_self_eq_norm_sq]
      rw [h1, hp_sq]
      change RCLike.re ⟪((1 + ε : ℝ) : ℂ) • f - (ContinuousLinearMap.adjoint A) (A f), f⟫_ℂ = _
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
        ContinuousLinearMap.adjoint_inner_left, map_sub, RCLike.re_to_complex,
        Complex.re_ofReal_mul]
      simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq]
      unfold formDefectSq; ring
    have hq_norm : ‖cfc q A g‖ ^ 2 = dirichletForm A g + ε * ‖g‖ ^ 2 := by
      have h1 : ‖cfc q A g‖ ^ 2 = RCLike.re ⟪(cfc q A * cfc q A) g, g⟫_ℂ := by
        change _ = RCLike.re ⟪cfc q A (cfc q A g), g⟫_ℂ
        have hadj : ContinuousLinearMap.adjoint (cfc q A) = cfc q A := hq_sa
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_self_eq_norm_sq]
      rw [h1, hq_sq]
      change RCLike.re ⟪((1 + ε : ℝ) : ℂ) • g - ((1 / 2 : ℝ) : ℂ) • (A g + (ContinuousLinearMap.adjoint A) g), g⟫_ℂ = _
      rw [inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
        inner_add_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.add_re]
      have hconj : (⟪g, A g⟫_ℂ).re = (⟪A g, g⟫_ℂ).re := by
        have h := congrArg Complex.re (inner_conj_symm (A g) g)
        rw [Complex.conj_re] at h
        exact h
      rw [hconj]
      simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq]
      unfold dirichletForm
      change (1 + ε) * ‖g‖ ^ 2 - 1 / 2 * (RCLike.re ⟪A g, g⟫_ℂ + RCLike.re ⟪A g, g⟫_ℂ) =
        RCLike.re ⟪g - A g, g⟫_ℂ + ε * ‖g‖ ^ 2
      rw [inner_sub_left, map_sub, inner_self_eq_norm_sq]
      ring
    calc ‖⟪(1 - A) f, g⟫_ℂ‖
        = ‖⟪(cfc q A * (cfc r A * cfc p A)) f, g⟫_ℂ‖ := by rw [hprod_1mA]
      _ = ‖⟪cfc r A (cfc p A f), cfc q A g⟫_ℂ‖ := by
          change ‖⟪cfc q A (cfc r A (cfc p A f)), g⟫_ℂ‖ = _
          have hadj : ContinuousLinearMap.adjoint (cfc q A) = cfc q A := hq_sa
          rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
      _ ≤ ‖cfc r A (cfc p A f)‖ * ‖cfc q A g‖ := norm_inner_le_norm _ _
      _ ≤ (K * ‖cfc p A f‖) * ‖cfc q A g‖ := by gcongr; exact hr_bound _
      _ = K * Real.sqrt (formDefectSq A f + ε * ‖f‖ ^ 2) *
            Real.sqrt (dirichletForm A g + ε * ‖g‖ ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg (cfc p A f)), hp_norm,
            ← Real.sqrt_sq (norm_nonneg (cfc q A g)), hq_norm]
  -- Pass to the limit ε = 1 / (n + 1) → 0
  have htend : Tendsto (fun n : ℕ =>
      K * Real.sqrt (formDefectSq A f + (1 / ((n : ℝ) + 1)) * ‖f‖ ^ 2) *
        Real.sqrt (dirichletForm A g + (1 / ((n : ℝ) + 1)) * ‖g‖ ^ 2))
      atTop (𝓝 (K * Real.sqrt (formDefectSq A f) * Real.sqrt (dirichletForm A g))) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => formDefectSq A f + (1 / ((n : ℝ) + 1)) * ‖f‖ ^ 2)
        atTop (𝓝 (formDefectSq A f)) := by
      simpa using tendsto_const_nhds.add (hinv.mul_const (‖f‖ ^ 2))
    have h2 : Tendsto (fun n : ℕ => dirichletForm A g + (1 / ((n : ℝ) + 1)) * ‖g‖ ^ 2)
        atTop (𝓝 (dirichletForm A g)) := by
      simpa using tendsto_const_nhds.add (hinv.mul_const (‖g‖ ^ 2))
    exact (tendsto_const_nhds.mul h1.sqrt).mul h2.sqrt
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n =>
    hε_bound (1 / ((n : ℝ) + 1)) (by positivity))

/-- Splitting a step (`L6834-L6853`, `CT:eq:formdefect`):
for a contraction `A` (`‖A‖ ≤ 1`) satisfying `SatisfiesFormBound A C` (`C ≥ 1`),
`ε = 1 / (4 * C ^ 2)`, `B = lazyStep ε A`, `uB` the unit `B`, and `T = A * uB⁻¹`:
1. `‖T‖ ≤ 1` (contractive)
2. For all `h : H`,
   `formDefectSq A h ≤ (2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε)) * (‖h‖ ^ 2 - ‖T h‖ ^ 2)`. -/
theorem formBound_splitting {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) {C : ℝ} (hC : 1 ≤ C)
    (hform : SatisfiesFormBound A C)
    (uB : (H →L[ℂ] H)ˣ) (huB : (uB : H →L[ℂ] H) = lazyStep (1 / (4 * C ^ 2)) A) :
    let ε := 1 / (4 * C ^ 2)
    let T : H →L[ℂ] H := A * (↑uB⁻¹ : H →L[ℂ] H)
    ‖T‖ ≤ 1 ∧
      ∀ h : H,
        formDefectSq A h ≤
          (2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε)) * (‖h‖ ^ 2 - ‖T h‖ ^ 2) := by
  intro ε T
  have hCpos : 0 < C := by linarith
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1mε : 0 < 1 - ε := by linarith
  have hAu_le : ∀ v : H, ‖A v‖ ≤ ‖v‖ := fun v =>
    (A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hA)
  have hd_nn : ∀ v : H, 0 ≤ formDefectSq A v := fun v => by
    unfold formDefectSq
    have := hAu_le v
    nlinarith [norm_nonneg (A v), norm_nonneg v]
  have he_le : ∀ g : H, dirichletForm A g ≤ 2 * ‖g‖ ^ 2 := fun g => by
    unfold dirichletForm
    have h1 : RCLike.re ⟪(1 - A) g, g⟫_ℂ ≤ ‖⟪(1 - A) g, g⟫_ℂ‖ := RCLike.re_le_norm _
    have h2 : ‖⟪(1 - A) g, g⟫_ℂ‖ ≤ ‖(1 - A) g‖ * ‖g‖ := norm_inner_le_norm _ _
    have h3 : ‖(1 - A) g‖ ≤ 2 * ‖g‖ := by
      calc ‖(1 - A) g‖ = ‖g - A g‖ := by simp
        _ ≤ ‖g‖ + ‖A g‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add le_rfl (hAu_le g)
        _ = 2 * ‖g‖ := by ring
    nlinarith [norm_nonneg g]
  have he_nn : ∀ g : H, 0 ≤ dirichletForm A g := fun g => by
    unfold dirichletForm
    change 0 ≤ RCLike.re ⟪g - A g, g⟫_ℂ
    rw [inner_sub_left, map_sub, inner_self_eq_norm_sq]
    have h1 : RCLike.re ⟪A g, g⟫_ℂ ≤ ‖⟪A g, g⟫_ℂ‖ := RCLike.re_le_norm _
    have h2 : ‖⟪A g, g⟫_ℂ‖ ≤ ‖A g‖ * ‖g‖ := norm_inner_le_norm _ _
    have h3 : ‖A g‖ * ‖g‖ ≤ ‖g‖ ^ 2 := by nlinarith [hAu_le g, norm_nonneg g]
    linarith
  have h1mA : ∀ u : H, ‖(1 - A) u‖ ≤ Real.sqrt 2 * C * Real.sqrt (formDefectSq A u) := fun u => by
    have hfb := hform u ((1 - A) u)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hfb
    have hsqrt_e : Real.sqrt (dirichletForm A ((1 - A) u)) ≤ Real.sqrt 2 * ‖(1 - A) u‖ := by
      calc Real.sqrt (dirichletForm A ((1 - A) u))
          ≤ Real.sqrt (2 * ‖(1 - A) u‖ ^ 2) := Real.sqrt_le_sqrt (he_le _)
        _ = Real.sqrt 2 * Real.sqrt (‖(1 - A) u‖ ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * ‖(1 - A) u‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    have hcomb : ‖(1 - A) u‖ ^ 2 ≤ (Real.sqrt 2 * C * Real.sqrt (formDefectSq A u)) * ‖(1 - A) u‖ := by
      calc ‖(1 - A) u‖ ^ 2
          ≤ C * Real.sqrt (formDefectSq A u) * Real.sqrt (dirichletForm A ((1 - A) u)) := hfb
        _ ≤ C * Real.sqrt (formDefectSq A u) * (Real.sqrt 2 * ‖(1 - A) u‖) := by
            gcongr
        _ = (Real.sqrt 2 * C * Real.sqrt (formDefectSq A u)) * ‖(1 - A) u‖ := by ring
    by_cases h0 : ‖(1 - A) u‖ = 0
    · rw [h0]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq] using hcomb) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  -- Exact identity: ‖B u‖^2 - ‖A u‖^2 = (1 - ε) * (d_A(u)^2 - ε * ‖(1 - A) u‖^2)
  have hB_diff : ∀ u : H,
      ‖(lazyStep ε A) u‖ ^ 2 - ‖A u‖ ^ 2 =
        (1 - ε) * (formDefectSq A u - ε * ‖(1 - A) u‖ ^ 2) := fun u => by
    have hBu : (lazyStep ε A) u = ((1 - ε : ℝ) : ℂ) • u + (ε : ℂ) • A u := by
      simp [lazyStep]
    have h1 : ‖(lazyStep ε A) u‖ ^ 2 =
        (1 - ε) ^ 2 * ‖u‖ ^ 2 + 2 * (1 - ε) * ε * RCLike.re ⟪u, A u⟫_ℂ + ε ^ 2 * ‖A u‖ ^ 2 := by
      rw [hBu, @norm_add_sq ℂ H]
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1mε.le,
        Real.norm_of_nonneg hε0.le, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        RCLike.re_to_complex, mul_pow]
      have hre_mul : (((ε : ℝ) : ℂ) * (((1 - ε : ℝ) : ℂ) * ⟪u, A u⟫_ℂ)).re =
          (1 - ε) * ε * (⟪u, A u⟫_ℂ).re := by
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      rw [hre_mul]
      ring
    have h2 : ‖(1 - A) u‖ ^ 2 = ‖u‖ ^ 2 - 2 * RCLike.re ⟪u, A u⟫_ℂ + ‖A u‖ ^ 2 := by
      have : (1 - A) u = u - A u := by simp
      rw [this, @norm_sub_sq ℂ H]
    rw [h1, h2]
    unfold formDefectSq
    ring
  have hB_ge : ∀ u : H,
      (1 / 2 : ℝ) * (1 - ε) * formDefectSq A u ≤ ‖(lazyStep ε A) u‖ ^ 2 - ‖A u‖ ^ 2 := fun u => by
    rw [hB_diff u]
    have hsq : ‖(1 - A) u‖ ^ 2 ≤ 2 * C ^ 2 * formDefectSq A u := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (h1mA u) 2
      have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrtd : Real.sqrt (formDefectSq A u) ^ 2 = formDefectSq A u := Real.sq_sqrt (hd_nn u)
      calc ‖(1 - A) u‖ ^ 2 ≤ (Real.sqrt 2 * C * Real.sqrt (formDefectSq A u)) ^ 2 := h
        _ = Real.sqrt 2 ^ 2 * C ^ 2 * Real.sqrt (formDefectSq A u) ^ 2 := by ring
        _ = 2 * C ^ 2 * formDefectSq A u := by rw [hsqrt2, hsqrtd]
    have hε_sq : ε * ‖(1 - A) u‖ ^ 2 ≤ (1 / 2 : ℝ) * formDefectSq A u := by
      calc ε * ‖(1 - A) u‖ ^ 2 ≤ ε * (2 * C ^ 2 * formDefectSq A u) := by gcongr
        _ = (1 / 2 : ℝ) * formDefectSq A u := by dsimp only [ε]; field_simp; ring
    nlinarith
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    rw [one_mul]
    set u : H := (↑uB⁻¹ : H →L[ℂ] H) h
    have hBu : (lazyStep ε A) u = h := by
      rw [← huB]
      change ((uB : H →L[ℂ] H) * (↑uB⁻¹ : H →L[ℂ] H)) h = h
      rw [Units.mul_inv]; rfl
    have hTh : T h = A u := rfl
    rw [hTh]
    have hdiff := hB_ge u
    rw [hBu] at hdiff
    have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - ε) * formDefectSq A u := by
      have := hd_nn u; positivity
    have hsq : ‖A u‖ ^ 2 ≤ ‖h‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (A u), norm_nonneg h]
  refine ⟨hT_norm, fun h => ?_⟩
  -- Triangle inequality for seminorm √(d_A(·)^2): √(d_A(x + y)^2) ≤ √(d_A(x)^2) + √(d_A(y)^2)
  have hd_tri : ∀ x y : H,
      Real.sqrt (formDefectSq A (x + y)) ≤
        Real.sqrt (formDefectSq A x) + Real.sqrt (formDefectSq A y) := fun x y => by
    have hquad : ∀ t : ℝ, 0 ≤ formDefectSq A (x + (t : ℂ) • y) := fun t => hd_nn _
    have hexp : ∀ t : ℝ, formDefectSq A (x + (t : ℂ) • y) =
        formDefectSq A x + 2 * t * (RCLike.re ⟪x, y⟫_ℂ - RCLike.re ⟪A x, A y⟫_ℂ) +
        t ^ 2 * formDefectSq A y := fun t => by
      unfold formDefectSq
      rw [map_add, map_smul, @norm_add_sq ℂ H, @norm_add_sq ℂ H]
      simp only [norm_smul, Complex.norm_real, inner_smul_right, RCLike.re_to_complex,
        Complex.re_ofReal_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    set b : ℝ := RCLike.re ⟪x, y⟫_ℂ - RCLike.re ⟪A x, A y⟫_ℂ
    have hcs : b ^ 2 ≤ formDefectSq A x * formDefectSq A y := by
      by_cases hy : formDefectSq A y = 0
      · by_contra hgt
        push Not at hgt
        rw [hy, mul_zero] at hgt
        have hb0 : b ≠ 0 := by intro hb; rw [hb] at hgt; linarith
        have := hquad (-(formDefectSq A x + 1) / (2 * b))
        rw [hexp, hy, mul_zero, add_zero] at this
        have : 2 * (-(formDefectSq A x + 1) / (2 * b)) * b = -(formDefectSq A x + 1) := by
          field_simp
        linarith
      · have hy_pos : 0 < formDefectSq A y := lt_of_le_of_ne (hd_nn y) (Ne.symm hy)
        have hq := hquad (-b / formDefectSq A y)
        rw [hexp] at hq
        have hcalc : formDefectSq A x + 2 * (-b / formDefectSq A y) * b +
            (-b / formDefectSq A y) ^ 2 * formDefectSq A y =
            (formDefectSq A x * formDefectSq A y - b ^ 2) / formDefectSq A y := by
          field_simp; ring
        rw [hcalc] at hq
        have hmul := mul_nonneg hq hy_pos.le
        rw [div_mul_cancel₀ _ hy_pos.ne'] at hmul
        linarith
    have hb_le : b ≤ Real.sqrt (formDefectSq A x) * Real.sqrt (formDefectSq A y) := by
      have : b ^ 2 ≤ (Real.sqrt (formDefectSq A x) * Real.sqrt (formDefectSq A y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hd_nn x), Real.sq_sqrt (hd_nn y)]; exact hcs
      nlinarith [mul_nonneg (Real.sqrt_nonneg (formDefectSq A x)) (Real.sqrt_nonneg (formDefectSq A y))]
    have h1 := hexp 1
    simp only [Complex.ofReal_one, one_smul, mul_one, one_pow] at h1
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    apply Real.sqrt_le_sqrt
    rw [h1, add_sq, Real.sq_sqrt (hd_nn x), Real.sq_sqrt (hd_nn y)]
    linarith
  set u : H := (↑uB⁻¹ : H →L[ℂ] H) h
  have hBu : (lazyStep ε A) u = h := by
    rw [← huB]
    change ((uB : H →L[ℂ] H) * (↑uB⁻¹ : H →L[ℂ] H)) h = h
    rw [Units.mul_inv]; rfl
  have hBu_sub : h = u + (-(ε : ℂ)) • ((1 - A) u) := by
    rw [← hBu]
    unfold lazyStep
    change ((1 - ε : ℝ) : ℂ) • u + (ε : ℂ) • A u = u + (-(ε : ℂ)) • (u - A u)
    push_cast
    module
  have hd_h : Real.sqrt (formDefectSq A h) ≤
      (1 + ε * Real.sqrt 2 * C) * Real.sqrt (formDefectSq A u) := by
    rw [hBu_sub]
    calc Real.sqrt (formDefectSq A (u + (-(ε : ℂ)) • (1 - A) u))
        ≤ Real.sqrt (formDefectSq A u) + Real.sqrt (formDefectSq A ((-(ε : ℂ)) • (1 - A) u)) :=
          hd_tri _ _
      _ ≤ Real.sqrt (formDefectSq A u) + ‖(-(ε : ℂ)) • (1 - A) u‖ := by
          gcongr
          rw [← Real.sqrt_sq (norm_nonneg _)]
          apply Real.sqrt_le_sqrt
          unfold formDefectSq
          linarith [sq_nonneg ‖A ((-(ε : ℂ)) • (1 - A) u)‖]
      _ = Real.sqrt (formDefectSq A u) + ε * ‖(1 - A) u‖ := by
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε0.le]
      _ ≤ Real.sqrt (formDefectSq A u) + ε * (Real.sqrt 2 * C * Real.sqrt (formDefectSq A u)) := by
          gcongr; exact h1mA u
      _ = (1 + ε * Real.sqrt 2 * C) * Real.sqrt (formDefectSq A u) := by ring
  have hd_h_sq : formDefectSq A h ≤ (1 + ε * Real.sqrt 2 * C) ^ 2 * formDefectSq A u := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd_h 2
    rw [Real.sq_sqrt (hd_nn h), mul_pow, Real.sq_sqrt (hd_nn u)] at hsq
    exact hsq
  have hge := hB_ge u
  rw [hBu] at hge
  have hTh : T h = A u := rfl
  rw [hTh]
  have hd_u_le : formDefectSq A u ≤ (2 / (1 - ε)) * (‖h‖ ^ 2 - ‖A u‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mε]
    linarith
  calc formDefectSq A h
      ≤ (1 + ε * Real.sqrt 2 * C) ^ 2 * formDefectSq A u := hd_h_sq
    _ ≤ (1 + ε * Real.sqrt 2 * C) ^ 2 * ((2 / (1 - ε)) * (‖h‖ ^ 2 - ‖A u‖ ^ 2)) := by
        gcongr
    _ = (2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε)) * (‖h‖ ^ 2 - ‖A u‖ ^ 2) := by ring

/-- Riesz realization on the closure of the range of a bounded linear map `W : H₁ →L[ℂ] H₂`:
if `‖⟪u, g⟫_ℂ‖ ≤ M * ‖W g‖` for all `g : H₁`, then there exists `z ∈ closure(range W)` with
`‖z‖ ≤ M` and `⟪z, W g⟫_ℂ = ⟪u, g⟫_ℂ` for all `g : H₁`. -/
lemma exists_riesz_in_closure_range {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (W : H₁ →L[ℂ] H₂) (u : H₁) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ g : H₁, ‖⟪u, g⟫_ℂ‖ ≤ M * ‖W g‖) :
    ∃ z : H₂, z ∈ (LinearMap.range W.toLinearMap).topologicalClosure ∧
      ‖z‖ ≤ M ∧ ∀ g : H₁, ⟪z, W g⟫_ℂ = ⟪u, g⟫_ℂ := by
  set K : Submodule ℂ H₂ := (LinearMap.range W.toLinearMap).topologicalClosure
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- For every y ∈ K, approximate by W(g_n) → y; ⟪u, g_n⟫ is Cauchy and converges to a unique limit
  have hex : ∀ y : K, ∃ c : ℂ, ∀ (g : ℕ → H₁), Tendsto (fun n => W (g n)) atTop (𝓝 (y : H₂)) →
      Tendsto (fun n => ⟪u, g n⟫_ℂ) atTop (𝓝 c) := by
    intro y
    have hmem : (y : H₂) ∈ closure (Set.range W) := by
      have hy : (y : H₂) ∈ (LinearMap.range W.toLinearMap).topologicalClosure := y.2
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at hy
      exact hy
    obtain ⟨g0, hg0⟩ := mem_closure_iff_seq_limit.mp hmem
    have hg0_seq : ∀ n, ∃ x : H₁, W x = g0 n := fun n => hg0.1 n
    choose a0 ha0 using hg0_seq
    have ha0_tend : Tendsto (fun n => W (a0 n)) atTop (𝓝 (y : H₂)) := by
      simpa only [ha0] using hg0.2
    have hcauchy : CauchySeq (fun n => ⟪u, a0 n⟫_ℂ) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hW_cauchy := Metric.cauchySeq_iff.mp ha0_tend.cauchySeq
      obtain ⟨N, hN⟩ := hW_cauchy (ε / (M + 1)) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← inner_sub_right]
      have h1 := hbound (a0 m - a0 n)
      rw [map_sub] at h1
      have h2 := hN m hm n hn
      rw [dist_eq_norm] at h2
      have h3 : M * ‖W (a0 m) - W (a0 n)‖ < (M + 1) * (ε / (M + 1)) := by
        have hM1 : 0 < M + 1 := by linarith
        have hnn : 0 ≤ ‖W (a0 m) - W (a0 n)‖ := norm_nonneg _
        nlinarith
      have h4 : (M + 1) * (ε / (M + 1)) = ε := mul_div_cancel₀ ε (by linarith)
      linarith
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨c, fun g hg => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (by linarith)
    have hdiff : Tendsto (fun n => W (g n) - W (a0 n)) atTop (𝓝 0) := by
      simpa using hg.sub ha0_tend
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hdiff (ε / (2 * (M + 1))) (by positivity)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (le_of_max_le_left hn)
    have h2 := hN2 n (le_of_max_le_right hn)
    rw [dist_zero_right] at h2
    have h3 : ‖⟪u, g n⟫_ℂ - ⟪u, a0 n⟫_ℂ‖ ≤ M * ‖W (g n) - W (a0 n)‖ := by
      rw [← inner_sub_right, ← map_sub]; exact hbound (g n - a0 n)
    have h4 : M * ‖W (g n) - W (a0 n)‖ < ε / 2 := by
      have hnn : 0 ≤ ‖W (g n) - W (a0 n)‖ := norm_nonneg _
      have h5 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp
      nlinarith
    calc dist ⟪u, g n⟫_ℂ c ≤ dist ⟪u, g n⟫_ℂ ⟪u, a0 n⟫_ℂ + dist ⟪u, a0 n⟫_ℂ c := dist_triangle _ _ _
      _ = ‖⟪u, g n⟫_ℂ - ⟪u, a0 n⟫_ℂ‖ + dist ⟪u, a0 n⟫_ℂ c := by rw [dist_eq_norm]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  choose φ_fun hφ_lim using hex
  have hφ_seq : ∀ y : K, ∃ g : ℕ → H₁, Tendsto (fun n => W (g n)) atTop (𝓝 (y : H₂)) := fun y => by
    have hmem : (y : H₂) ∈ closure (Set.range W) := by
      have hy : (y : H₂) ∈ (LinearMap.range W.toLinearMap).topologicalClosure := y.2
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at hy
      exact hy
    obtain ⟨g0, hg0⟩ := mem_closure_iff_seq_limit.mp hmem
    choose a0 ha0 using fun n => hg0.1 n
    exact ⟨a0, by simpa only [ha0] using hg0.2⟩
  have hφ_add : ∀ x y : K, φ_fun (x + y) = φ_fun x + φ_fun y := fun x y => by
    obtain ⟨gx, hgx⟩ := hφ_seq x
    obtain ⟨gy, hgy⟩ := hφ_seq y
    have hxy : Tendsto (fun n => W (gx n + gy n)) atTop (𝓝 ((x + y : K) : H₂)) := by
      rw [Submodule.coe_add]
      simpa only [map_add] using hgx.add hgy
    have hl1 := hφ_lim (x + y) (fun n => gx n + gy n) hxy
    have hl2 : Tendsto (fun n => ⟪u, gx n + gy n⟫_ℂ) atTop (𝓝 (φ_fun x + φ_fun y)) := by
      simpa only [inner_add_right] using (hφ_lim x gx hgx).add (hφ_lim y gy hgy)
    exact tendsto_nhds_unique hl1 hl2
  have hφ_smul : ∀ (a : ℂ) (x : K), φ_fun (a • x) = a * φ_fun x := fun a x => by
    obtain ⟨gx, hgx⟩ := hφ_seq x
    have hax : Tendsto (fun n => W (a • gx n)) atTop (𝓝 ((a • x : K) : H₂)) := by
      rw [SetLike.val_smul]
      simpa only [map_smul] using hgx.const_smul a
    have hl1 := hφ_lim (a • x) (fun n => a • gx n) hax
    have hl2 : Tendsto (fun n => ⟪u, a • gx n⟫_ℂ) atTop (𝓝 (a * φ_fun x)) := by
      simpa only [inner_smul_right] using (hφ_lim x gx hgx).const_mul a
    exact tendsto_nhds_unique hl1 hl2
  have hφ_bound : ∀ x : K, ‖φ_fun x‖ ≤ M * ‖x‖ := fun x => by
    obtain ⟨gx, hgx⟩ := hφ_seq x
    have hl1 := (hφ_lim x gx hgx).norm
    have hl2 : Tendsto (fun n => M * ‖W (gx n)‖) atTop (𝓝 (M * ‖x‖)) := by
      simpa using hgx.norm.const_mul M
    exact le_of_tendsto_of_tendsto hl1 hl2 (Filter.Eventually.of_forall fun n => hbound (gx n))
  let φ_lin : K →ₗ[ℂ] ℂ := ⟨⟨φ_fun, hφ_add⟩, hφ_smul⟩
  let φ : StrongDual ℂ K := φ_lin.mkContinuous M hφ_bound
  have hφ_norm : ‖φ‖ ≤ M := LinearMap.mkContinuous_norm_le φ_lin hM hφ_bound
  let zK : K := (InnerProductSpace.toDual ℂ K).symm φ
  refine ⟨(zK : H₂), zK.2, ?_, fun g => ?_⟩
  · have h1 : ‖(zK : H₂)‖ = ‖zK‖ := rfl
    rw [h1, LinearIsometryEquiv.norm_map]
    exact hφ_norm
  · let yK : K := ⟨W g, Submodule.le_topologicalClosure _ ⟨g, rfl⟩⟩
    have hinner : ⟪(zK : H₂), W g⟫_ℂ = ⟪zK, yK⟫_ℂ := rfl
    rw [hinner, InnerProductSpace.toDual_symm_apply]
    change φ_fun yK = ⟪u, g⟫_ℂ
    have hconst : Tendsto (fun _ : ℕ => W g) atTop (𝓝 ((yK : H₂))) := tendsto_const_nhds
    exact tendsto_nhds_unique (hφ_lim yK (fun _ => g) hconst) tendsto_const_nhds

lemma formBound_coef_le {C : ℝ} (hC : 1 ≤ C) :
    let ε : ℝ := 1 / (4 * C ^ 2)
    C ^ 2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (ε * (1 - ε) ^ 2) ≤ (4 * C ^ 2) ^ 2 := by
  intro ε
  have hCpos : 0 < C := by linarith
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε14 : ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnum : 1 + ε * Real.sqrt 2 * C ≤ 11 / 8 := by
    have h1 : ε * Real.sqrt 2 * C = Real.sqrt 2 / (4 * C) := by dsimp only [ε]; field_simp
    have h2 : Real.sqrt 2 / (4 * C) ≤ Real.sqrt 2 / 4 := by gcongr; nlinarith
    linarith
  have hden : (3 / 4 : ℝ) ≤ 1 - ε := by linarith
  have hfrac : (1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq1 : (1 + ε * Real.sqrt 2 * C) ^ 2 ≤ (11 / 8) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnum 2
    have hsq2 : (3 / 4 : ℝ) ^ 2 ≤ (1 - ε) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hden 2
    nlinarith
  have hC_div_ε : C ^ 2 / ε = 4 * C ^ 4 := by dsimp only [ε]; field_simp
  calc C ^ 2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (ε * (1 - ε) ^ 2)
      = (C ^ 2 / ε) * ((1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε) ^ 2) := mul_div_mul_comm _ _ _ _
    _ ≤ (4 * C ^ 4) * 4 := by rw [hC_div_ε]; gcongr
    _ = (4 * C ^ 2) ^ 2 := by ring

/-- Finite-horizon reverse-martingale representation for nonreversible steps (`L6855-L6906`):
for commuting Markov operators `A_j` satisfying `SatisfiesFormBound (A_j).op C` (`C ≥ 1`),
there exist a Rota path dilation `D` and `Z : L2Space D.Ω D.ℙ` with `‖Z‖ ≤ 4 * C^2 * ‖f‖` and
`P_n f = f - J^* Z + J^* (E n Z)` for all `n ≤ N`. -/
theorem formBound_finite_representation {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν)
    (A : ℕ → MarkovOp ν) {C : ℝ} (hC : 1 ≤ C)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hform : ∀ j, SatisfiesFormBound (A j).op C)
    (N : ℕ) (f : L2Space X ν) :
    ∃ (B : Fin N → MarkovOp ν) (D : RotaPathDilation ν N (fun j => (B j).op))
      (Z : L2Space D.Ω D.ℙ),
      ‖Z‖ ≤ (4 * C ^ 2) * ‖f‖ ∧
      ∀ n : Fin (N + 1),
        opProd (fun j => (A j).op) n.1 f =
          f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z) := by
  set ε : ℝ := 1 / (4 * C ^ 2)
  have hCpos : 0 < C := by linarith
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε14 : ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε1 : ε ≤ 1 := by linarith
  have h1mε : 0 < 1 - ε := by linarith
  let B : Fin N → MarkovOp ν := fun j => lazyStepMarkovOp (A j.1) hε0.le hε1
  have hB_op : ∀ j : Fin N, (B j).op = lazyStep ε (A j.1).op := fun _ => rfl
  let D : RotaPathDilation ν N (fun j => (B j).op) := R.dilate N B
  let S : NonreversibleRotaSteps D := R.nonreversible_steps N B
  have hunits : ∀ j : Fin N, IsUnit (B j).op := fun j =>
    (lazyStep_isUnit (A j.1).op_norm_le hε0 hε14).1
  let uB : Fin N → (L2Space X ν →L[ℂ] L2Space X ν)ˣ := fun j => (hunits j).unit
  have huB : ∀ j : Fin N, (uB j : L2Space X ν →L[ℂ] L2Space X ν) = (B j).op := fun j =>
    (hunits j).unit_spec
  let A' : ℕ → L2Space X ν →L[ℂ] L2Space X ν := fun j => if h : j < N then (A j).op else 1
  let B' : ℕ → L2Space X ν →L[ℂ] L2Space X ν := fun j => if h : j < N then (B ⟨j, h⟩).op else 1
  let Binv : ℕ → L2Space X ν →L[ℂ] L2Space X ν := fun j => if h : j < N then (↑(uB ⟨j, h⟩)⁻¹) else 1
  let T : ℕ → L2Space X ν →L[ℂ] L2Space X ν := fun j => A' j * Binv j
  let hvec : ℕ → L2Space X ν := fun j => opProd T j f
  have hAB_comm : ∀ i j, A' i * B' j = B' j * A' i := fun i j => by
    dsimp only [A', B']; split_ifs with hi hj
    · exact (lazyStep_commute (hcomm j i) ε).symm
    · simp
    · simp
    · simp
  have hBB_comm : ∀ i j, B' i * B' j = B' j * B' i := fun i j => by
    dsimp only [B']; split_ifs with hi hj
    · exact lazyStep_commute (lazyStep_commute (hcomm i j).symm ε).symm ε
    · simp
    · simp
    · simp
  have hABinv_comm : ∀ i j, A' i * Binv j = Binv j * A' i := fun i j => by
    dsimp only [Binv]; split_ifs with hj
    · refine (unit_inv_commute (uB ⟨j, hj⟩) (A' i) ?_).symm
      rw [huB]; have := hAB_comm i j; simpa [B', hj] using this.symm
    · simp
  have hBBinv_comm : ∀ i j, B' i * Binv j = Binv j * B' i := fun i j => by
    dsimp only [Binv]; split_ifs with hj
    · refine (unit_inv_commute (uB ⟨j, hj⟩) (B' i) ?_).symm
      rw [huB]; have := hBB_comm i j; simpa [B', hj] using this.symm
    · simp
  have hBinvBinv_comm : ∀ i j, Binv i * Binv j = Binv j * Binv i := fun i j => by
    dsimp only [Binv]; split_ifs with hi hj
    · exact unit_inv_commute (uB ⟨i, hi⟩) (↑(uB ⟨j, hj⟩)⁻¹)
        (by rw [huB]; exact (unit_inv_commute (uB ⟨j, hj⟩) (B ⟨i, hi⟩).op
          (by rw [huB]; exact lazyStep_commute (lazyStep_commute (hcomm j i).symm ε).symm ε)).symm)
    · simp
    · simp
    · simp
  have hTT_comm : ∀ i j, T i * T j = T j * T i := fun i j => by
    have hAA : A' i * A' j = A' j * A' i := by
      dsimp only [A']; split_ifs with hi hj
      · exact hcomm i j
      · simp
      · simp
      · simp
    dsimp only [T]
    calc A' i * Binv i * (A' j * Binv j)
        = A' i * (Binv i * A' j) * Binv j := by simp only [mul_assoc]
      _ = A' i * (A' j * Binv i) * Binv j := by rw [← hABinv_comm j i]
      _ = (A' i * A' j) * (Binv i * Binv j) := by simp only [mul_assoc]
      _ = (A' j * A' i) * (Binv j * Binv i) := by rw [hAA, hBinvBinv_comm i j]
      _ = A' j * (A' i * Binv j) * Binv i := by simp only [mul_assoc]
      _ = A' j * (Binv j * A' i) * Binv i := by rw [hABinv_comm i j]
      _ = A' j * Binv j * (A' i * Binv i) := by simp only [mul_assoc]
  -- Lower bound ‖S.W j g‖^2 ≥ 2 ε (1 - ε) * dirichletForm (A j) g
  have hW_dir : ∀ (j : Fin N) (g : L2Space X ν),
      2 * ε * (1 - ε) * dirichletForm (A j.1).op g ≤ ‖S.W j g‖ ^ 2 := fun j g => by
    rw [S.W_norm_sq j g]
    have hadjB : ContinuousLinearMap.adjoint (B j).op =
        ((1 - ε : ℝ) : ℂ) • (1 : L2Space X ν →L[ℂ] L2Space X ν) +
          (ε : ℂ) • ContinuousLinearMap.adjoint (A j.1).op := by
      rw [hB_op j]; unfold lazyStep
      rw [map_add, map_smulₛₗ, map_smulₛₗ]
      have h1adj : ContinuousLinearMap.adjoint (1 : L2Space X ν →L[ℂ] L2Space X ν) = 1 :=
        ContinuousLinearMap.adjoint_id
      rw [h1adj]
      simp [Complex.conj_ofReal]
    have hnormB : ‖ContinuousLinearMap.adjoint (B j).op g‖ ^ 2 =
        (1 - ε) ^ 2 * ‖g‖ ^ 2 +
          2 * (1 - ε) * ε * RCLike.re ⟪(A j.1).op g, g⟫_ℂ +
          ε ^ 2 * ‖ContinuousLinearMap.adjoint (A j.1).op g‖ ^ 2 := by
      rw [hadjB]
      change ‖((1 - ε : ℝ) : ℂ) • g + (ε : ℂ) • ContinuousLinearMap.adjoint (A j.1).op g‖ ^ 2 = _
      rw [@norm_add_sq ℂ (L2Space X ν)]
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1mε.le,
        Real.norm_of_nonneg hε0.le, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        RCLike.re_to_complex, mul_pow]
      have hre_mul : (((ε : ℝ) : ℂ) * (((1 - ε : ℝ) : ℂ) * ⟪g, ContinuousLinearMap.adjoint (A j.1).op g⟫_ℂ)).re =
          (1 - ε) * ε * (⟪(A j.1).op g, g⟫_ℂ).re := by
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
          ContinuousLinearMap.adjoint_inner_right]
        ring
      rw [hre_mul]
      ring
    have hAstar_le : ‖ContinuousLinearMap.adjoint (A j.1).op g‖ ≤ ‖g‖ := by
      calc ‖ContinuousLinearMap.adjoint (A j.1).op g‖
          ≤ ‖ContinuousLinearMap.adjoint (A j.1).op‖ * ‖g‖ :=
            (ContinuousLinearMap.adjoint (A j.1).op).le_opNorm g
        _ = ‖(A j.1).op‖ * ‖g‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ 1 * ‖g‖ := by gcongr; exact (A j.1).op_norm_le
        _ = ‖g‖ := one_mul _
    have hAstar_sq : ‖ContinuousLinearMap.adjoint (A j.1).op g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      nlinarith [norm_nonneg (ContinuousLinearMap.adjoint (A j.1).op g), norm_nonneg g]
    have hdir : dirichletForm (A j.1).op g = ‖g‖ ^ 2 - RCLike.re ⟪(A j.1).op g, g⟫_ℂ := by
      unfold dirichletForm
      change RCLike.re ⟪g - (A j.1).op g, g⟫_ℂ = _
      rw [inner_sub_left, map_sub, inner_self_eq_norm_sq]
    rw [hnormB, hdir]
    nlinarith [sq_nonneg ε]
  -- Construct Z_j ∈ closure(range (S.W j)) for each j : Fin N via Riesz
  have hZ_step : ∀ j : Fin N, ∃ z : L2Space D.Ω D.ℙ,
      z ∈ (LinearMap.range (S.W j).toLinearMap).topologicalClosure ∧
      ‖z‖ ^ 2 ≤ (4 * C ^ 2) ^ 2 * (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2) ∧
      ∀ g : L2Space X ν, ⟪z, S.W j g⟫_ℂ = ⟪(1 - (A j.1).op) (hvec j.1), g⟫_ℂ := fun j => by
    set Mj : ℝ := C * Real.sqrt (formDefectSq (A j.1).op (hvec j.1)) / Real.sqrt (2 * ε * (1 - ε))
    have hMj_nn : 0 ≤ Mj := by dsimp only [Mj]; positivity
    have hbound : ∀ g : L2Space X ν, ‖⟪(1 - (A j.1).op) (hvec j.1), g⟫_ℂ‖ ≤ Mj * ‖S.W j g‖ := fun g => by
      have hfb := hform j.1 (hvec j.1) g
      have hsqrt_dir : Real.sqrt (dirichletForm (A j.1).op g) ≤
          ‖S.W j g‖ / Real.sqrt (2 * ε * (1 - ε)) := by
        have h1 : Real.sqrt (2 * ε * (1 - ε)) * Real.sqrt (dirichletForm (A j.1).op g) ≤ ‖S.W j g‖ := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg (S.W j g))]
          exact Real.sqrt_le_sqrt (hW_dir j g)
        exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
      calc ‖⟪(1 - (A j.1).op) (hvec j.1), g⟫_ℂ‖
          ≤ C * Real.sqrt (formDefectSq (A j.1).op (hvec j.1)) * Real.sqrt (dirichletForm (A j.1).op g) := hfb
        _ ≤ C * Real.sqrt (formDefectSq (A j.1).op (hvec j.1)) * (‖S.W j g‖ / Real.sqrt (2 * ε * (1 - ε))) := by
            gcongr
        _ = Mj * ‖S.W j g‖ := by dsimp only [Mj]; ring
    obtain ⟨z, hz_mem, hz_norm, hz_inner⟩ := exists_riesz_in_closure_range (S.W j)
      ((1 - (A j.1).op) (hvec j.1)) hMj_nn hbound
    refine ⟨z, hz_mem, ?_, hz_inner⟩
    obtain ⟨hT_le, hsplit_all⟩ := formBound_splitting (A j.1).op_norm_le hC (hform j.1) (uB j) (huB j)
    have hsplit := hsplit_all (hvec j.1)
    have hh_succ : ((A j.1).op * (↑(uB j)⁻¹)) (hvec j.1) = hvec (j.1 + 1) := by
      dsimp only [hvec, opProd]
      rw [opProd_commute T (T j.1) (fun l => hTT_comm l j.1) j.1]
      simp [T, A', Binv, j.2]
    rw [hh_succ] at hsplit
    have hd_nn : 0 ≤ formDefectSq (A j.1).op (hvec j.1) := by
      unfold formDefectSq
      have h1 : ‖(A j.1).op (hvec j.1)‖ ≤ ‖hvec j.1‖ :=
        ((A j.1).op.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (A j.1).op_norm_le)
      nlinarith [norm_nonneg ((A j.1).op (hvec j.1)), norm_nonneg (hvec j.1)]
    have hdiff_nn : 0 ≤ ‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2 := by
      have hc_pos : 0 < 2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε) := by positivity
      by_contra hlt
      push Not at hlt
      have : (2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε)) * (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hc_pos hlt
      linarith
    have hMj_sq : Mj ^ 2 = C ^ 2 * formDefectSq (A j.1).op (hvec j.1) / (2 * ε * (1 - ε)) := by
      dsimp only [Mj]
      rw [div_pow, mul_pow, Real.sq_sqrt hd_nn, Real.sq_sqrt (by positivity)]
    have hcoef_le : C ^ 2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (ε * (1 - ε) ^ 2) ≤ (4 * C ^ 2) ^ 2 :=
      formBound_coef_le hC
    calc ‖z‖ ^ 2 ≤ Mj ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
      _ = C ^ 2 * formDefectSq (A j.1).op (hvec j.1) / (2 * ε * (1 - ε)) := hMj_sq
      _ ≤ C ^ 2 * ((2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (1 - ε)) * (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2)) /
            (2 * ε * (1 - ε)) := by gcongr
      _ = (C ^ 2 * (1 + ε * Real.sqrt 2 * C) ^ 2 / (ε * (1 - ε) ^ 2)) *
            (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2) := by field_simp
      _ ≤ (4 * C ^ 2) ^ 2 * (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2) := by gcongr
  choose z hz_mem hz_norm hz_inner using hZ_step
  -- Each z_j lies in the fixed-point space of (E_j - E_{j+1}) by continuity
  have hz_proj : ∀ j : Fin N, (D.E j.castSucc - D.E j.succ) (z j) = z j := fun j => by
    let Pdiff : L2Space D.Ω D.ℙ →L[ℂ] L2Space D.Ω D.ℙ := D.E j.castSucc - D.E j.succ
    have hclosed : IsClosed {w : L2Space D.Ω D.ℙ | Pdiff w = w} :=
      isClosed_eq Pdiff.continuous continuous_id
    have hsub : (LinearMap.range (S.W j).toLinearMap : Set (L2Space D.Ω D.ℙ)) ⊆ {w | Pdiff w = w} := by
      rintro _ ⟨g, rfl⟩
      exact S.W_in_diff j g
    have hmem : z j ∈ closure (LinearMap.range (S.W j).toLinearMap : Set (L2Space D.Ω D.ℙ)) := hz_mem j
    exact closure_minimal hsub hclosed hmem
  let Z : L2Space D.Ω D.ℙ := ∑ j : Fin N, z j
  have hortho := reverse_martingale_increment_ortho D.E D.E_selfAdjoint D.E_idempotent D.E_nested z hz_proj
  -- Identify J^* z_j = P_j f - P_{j+1} f via S.Jstar_of_inner
  have hJstar_z : ∀ j : Fin N,
      ContinuousLinearMap.adjoint D.J (z j) =
        opProd (fun l => (A l).op) j.1 f - opProd (fun l => (A l).op) (j.1 + 1) f := fun j => by
    rw [S.Jstar_of_inner j (z j) ((1 - (A j.1).op) (hvec j.1)) (hz_mem j) (hz_inner j)]
    have hcomm_1A : opProd B' j.1 * (1 - (A j.1).op) = (1 - (A j.1).op) * opProd B' j.1 := by
      refine opProd_commute B' (1 - (A j.1).op) (fun l => ?_) j.1
      rw [mul_sub, sub_mul, mul_one, one_mul]
      have hl := hAB_comm j.1 l
      simpa [A', j.2] using hl.symm
    have hBT : opProd B' j.1 * opProd T j.1 = opProd A' j.1 := by
      have hT_split : opProd T j.1 = opProd A' j.1 * opProd Binv j.1 :=
        opProd_mul A' Binv hABinv_comm j.1
      have hcomm_BA : opProd B' j.1 * opProd A' j.1 = opProd A' j.1 * opProd B' j.1 := by
        refine opProd_commute B' (opProd A' j.1) (fun l => ?_) j.1
        exact (opProd_commute A' (B' l) (fun m => hAB_comm m l) j.1).symm
      have hBBinv : opProd B' j.1 * opProd Binv j.1 = 1 := by
        rw [← opProd_mul B' Binv hBBinv_comm j.1]
        have h1 : opProd (fun l => B' l * Binv l) j.1 = opProd (fun _ => 1) j.1 :=
          opProd_congr _ _ fun l _ => by
            dsimp only [B', Binv]; split_ifs with hl
            · rw [← huB ⟨l, hl⟩, Units.mul_inv]
            · simp
        rw [h1]; clear h1
        induction j.1 with | zero => rfl | succ k ih => simp [opProd, ih]
      rw [hT_split, ← mul_assoc, hcomm_BA, mul_assoc, hBBinv, mul_one]
    have hA'_eq : opProd A' j.1 = opProd (fun l => (A l).op) j.1 :=
      opProd_congr _ _ fun l hl => by simp [A', Nat.lt_trans hl j.2]
    have hcomm_1A_A : (1 - (A j.1).op) * opProd A' j.1 = opProd A' j.1 * (1 - (A j.1).op) := by
      refine (opProd_commute A' (1 - (A j.1).op) (fun l => ?_) j.1).symm
      rw [mul_sub, sub_mul, mul_one, one_mul]
      dsimp only [A']; split_ifs with hl
      · rw [hcomm l j.1]
      · simp
    change (opProd B' j.1 * (1 - (A j.1).op) * opProd T j.1) f = _
    rw [hcomm_1A, mul_assoc, hBT, hcomm_1A_A, hA'_eq, mul_sub, mul_one]
    rfl
  refine ⟨B, D, Z, ?_, ?_⟩
  · -- Norm bound ‖Z‖ ≤ (4 * C^2) * ‖f‖
    have hZ_sq : ‖Z‖ ^ 2 ≤ ((4 * C ^ 2) * ‖f‖) ^ 2 := by
      have htele : ∑ j : Fin N, (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2) = ‖hvec 0‖ ^ 2 - ‖hvec N‖ ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ‖hvec k‖ ^ 2 - ‖hvec (k + 1)‖ ^ 2) N]
        exact sum_range_sub_succ (fun k => ‖hvec k‖ ^ 2) N
      calc ‖Z‖ ^ 2 = ∑ j : Fin N, ‖z j‖ ^ 2 := hortho.1
        _ ≤ ∑ j : Fin N, (4 * C ^ 2) ^ 2 * (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hz_norm j
        _ = (4 * C ^ 2) ^ 2 * ∑ j : Fin N, (‖hvec j.1‖ ^ 2 - ‖hvec (j.1 + 1)‖ ^ 2) := by
            rw [← Finset.mul_sum]
        _ = (4 * C ^ 2) ^ 2 * (‖f‖ ^ 2 - ‖hvec N‖ ^ 2) := by
            rw [htele]; simp [hvec, opProd]
        _ ≤ (4 * C ^ 2) ^ 2 * ‖f‖ ^ 2 := by
            have : 0 ≤ (4 * C ^ 2) ^ 2 := by positivity
            nlinarith [sq_nonneg ‖hvec N‖]
        _ = ((4 * C ^ 2) * ‖f‖) ^ 2 := by ring
    nlinarith [norm_nonneg Z, show 0 ≤ (4 * C ^ 2) * ‖f‖ by positivity]
  · -- Representation P_n f = f - J^* Z + J^* (E_n Z)
    intro n
    have hZ_sub : ContinuousLinearMap.adjoint D.J (Z - D.E n Z) =
        f - opProd (fun l => (A l).op) n.1 f := by
      rw [hortho.2 n, map_sum]
      calc ∑ j : Fin N with j.1 < n.1, ContinuousLinearMap.adjoint D.J (z j)
          = ∑ j : Fin N with j.1 < n.1,
              (opProd (fun l => (A l).op) j.1 f - opProd (fun l => (A l).op) (j.1 + 1) f) :=
            Finset.sum_congr rfl fun j _ => hJstar_z j
        _ = ∑ k ∈ Finset.range n.1,
              (opProd (fun l => (A l).op) k f - opProd (fun l => (A l).op) (k + 1) f) := by
            refine Finset.sum_nbij (fun j => j.1) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro j1 _ j2 _ h; exact Fin.ext h
            · intro k hk
              have hkn : k < n.1 := Finset.mem_range.mp hk
              exact ⟨⟨k, Nat.lt_of_lt_of_le hkn (Nat.le_of_lt_succ n.2)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn⟩, rfl⟩
            · intro _ _; rfl
        _ = opProd (fun l => (A l).op) 0 f - opProd (fun l => (A l).op) n.1 f := by
            generalize n.1 = m
            induction m with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih]; abel
        _ = f - opProd (fun l => (A l).op) n.1 f := by simp [opProd]
    rw [map_sub] at hZ_sub
    have hEq : opProd (fun l => (A l).op) n.1 f =
        f - (ContinuousLinearMap.adjoint D.J Z - ContinuousLinearMap.adjoint D.J (D.E n Z)) := by
      rw [hZ_sub]; abel
    rw [hEq]; abel

/-- **Theorem (`CT:Theorem 2` = `CT:thm:formsteps`):**
For commuting Markov operators `A_j` preserving `ν` satisfying `SatisfiesFormBound (A_j).op C`
(`C ≥ 1`), `P_n = A_0 ⋯ A_{n-1}`, and every `f ∈ L^2(ν)`:
1. `‖sup_{n ≥ 0} |P_n f|‖_2 ≤ (1 + 12 * C^2) ‖f‖_2`
2. For all `r > 2`, `‖V^r(P_n f : n ≥ 0)‖_2 ≤ (4 * M.C_lep * C^2) * √(r / (r - 2)) * ‖f‖_2`
3. `P_n f` converges almost everywhere and in `L^2(ν)`. -/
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
  have h := max_var_conv_of_finite_representation M
    (fun n => opProd (fun j => (A j).op) n f) f (K := 4 * C ^ 2) (by positivity)
    (fun N => formBound_finite_representation R A hC hcomm hform N f)
  have h1 : 1 + 3 * (4 * C ^ 2) = 1 + 12 * C ^ 2 := by ring
  have h2 : (4 * C ^ 2) * M.C_lep = 4 * M.C_lep * C ^ 2 := by ring
  simpa only [h1, h2] using h

/-- Corollary (`CT:Theorem 2`, normal spectral angle case `CT:eq:normalangle`). -/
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
    (∃ g : L2Space X ν, Tendsto P atTop (𝓝 g)) :=
  ct_theorem_2 R M A hK hcomm (fun j => normalAngle_implies_formBound (A j).op_norm_le hK (hang j)) f

end

end JumpsMultipleErgodic.MarkovForm
