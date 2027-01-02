-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Markov
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

/-!
# Section 11.1 (`CT:Theorem 1` = `CT:thm:reversible`): Products of commuting reversible Markov operators

Proves:
- Lazy step construction `lazyStepMarkovOp`, invertibility of `B_j` and `1 + B_j`
- Elementary spectral inequality `(1 - a)/(ε(1 + b)) ≤ (16/δ^2)(1 - a^2/b^2)` and its
  Hilbert-space operator version via Mathlib's continuous functional calculus (`cfc_nonneg`)
- Reverse-martingale representation `P_n f = f - J^* Z + J^* E_n Z` with `‖Z‖ ≤ (4/δ) ‖f‖`
- `CT:Theorem 1` (`ct_theorem_1`):
  * `L^2` maximal bound `‖sup_{n ≥ 0} |P_n f|‖_2 ≤ (1 + 12 / δ) ‖f‖_2`
  * `L^2` `r`-variation bound `‖V^r(P_n f : n ≥ 0)‖_2 ≤ (4 * C_lep / δ) * √(r / (r - 2)) * ‖f‖_2`
  * Almost everywhere and `L^2` convergence of `P_n f`.
-/

namespace JumpsMultipleErgodic.MarkovReversible

open MeasureTheory ProbabilityTheory Finset Filter Topology JumpsMultipleErgodic.Markov
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

universe u

/-- Scalar inequality from Section 11.1 (`L6755-L6762`):
for `0 < δ ≤ 1`, `ε = δ/4`, `-1 + δ ≤ a ≤ 1`, and `b = 1 - ε + ε a`:
`1/2 ≤ b` and `(1 - a) / (ε * (1 + b)) ≤ (16 / δ ^ 2) * (1 - a ^ 2 / b ^ 2)`. -/
theorem reversible_scalar_ineq {δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ha_lo : -1 + δ ≤ a) (ha_hi : a ≤ 1) :
    let ε := δ / 4
    let b := 1 - ε + ε * a
    (1 / 2 : ℝ) ≤ b ∧
      (1 - a) / (ε * (1 + b)) ≤ (16 / δ ^ 2) * (1 - a ^ 2 / b ^ 2) := by
  intro ε b
  have hb_lo : (1 / 2 : ℝ) ≤ b := by
    dsimp only [b, ε]
    nlinarith
  have hb_hi : b ≤ 1 := by
    dsimp only [b, ε]
    nlinarith
  have hb_pos : 0 < b := by linarith
  have h1b_pos : 0 < 1 + b := by linarith
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  refine ⟨hb_lo, ?_⟩
  have hba : b - a = (1 - ε) * (1 - a) := by dsimp only [b]; ring
  have hba_sum : δ / 2 ≤ b + a := by
    dsimp only [b, ε]
    nlinarith
  rw [div_le_iff₀ (mul_pos hε_pos h1b_pos)]
  have h1 : 1 - a ^ 2 / b ^ 2 = ((b - a) * (b + a)) / b ^ 2 := by
    field_simp
    ring
  rw [h1, hba]
  have hden : 0 < δ ^ 2 * b ^ 2 := by positivity
  suffices h : (1 - a) * (δ ^ 2 * b ^ 2) ≤
      16 * ((1 - ε) * (1 - a) * (b + a)) * (ε * (1 + b)) by
    have hmul : (16 / δ ^ 2) * ((1 - ε) * (1 - a) * (b + a) / b ^ 2) * (ε * (1 + b)) =
        (16 * ((1 - ε) * (1 - a) * (b + a)) * (ε * (1 + b))) / (δ ^ 2 * b ^ 2) := by
      field_simp
    rw [hmul, le_div_iff₀ hden]
    exact h
  have h1ma : 0 ≤ 1 - a := by linarith
  have hcoef : δ ^ 2 * b ^ 2 ≤ 16 * (1 - ε) * (b + a) * (ε * (1 + b)) := by
    have h1me : (3 / 4 : ℝ) ≤ 1 - ε := by dsimp only [ε]; linarith
    have h1pb : (3 / 2 : ℝ) ≤ 1 + b := by linarith
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have hprod : (3 / 4 : ℝ) * (δ / 2) * ((δ / 4) * (3 / 2)) ≤
        (1 - ε) * (b + a) * (ε * (1 + b)) := by
      have h1' : (3 / 4 : ℝ) * (δ / 2) ≤ (1 - ε) * (b + a) := by nlinarith
      have h2' : (δ / 4) * (3 / 2) ≤ ε * (1 + b) := by dsimp only [ε]; nlinarith
      have h1nn : 0 ≤ (3 / 4 : ℝ) * (δ / 2) := by positivity
      have h2nn : 0 ≤ (δ / 4) * (3 / 2) := by positivity
      nlinarith
    nlinarith
  nlinarith

/-- Convex combination kernel `(1 - ε) δ_x + ε κ(x)` for `0 ≤ ε ≤ 1`. -/
def lazyKernel {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (ε : ℝ) : Kernel X X where
  toFun x := ENNReal.ofReal (1 - ε) • Measure.dirac x + ENNReal.ofReal ε • κ x
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    have h1 : Measurable (fun x : X => ENNReal.ofReal (1 - ε) * Measure.dirac x s) :=
      ((Measure.measurable_coe hs).comp Measure.measurable_dirac).const_mul _
    have h2 : Measurable (fun x : X => ENNReal.ofReal ε * κ x s) :=
      ((Measure.measurable_coe hs).comp κ.measurable).const_mul _
    have h12 : Measurable (fun x : X => ENNReal.ofReal (1 - ε) * Measure.dirac x s + ENNReal.ofReal ε * κ x s) :=
      Measurable.add h1 h2
    simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using h12

/-- Helper theorems for `lazyStepMarkovOp` (keeping the `def` complete). -/
theorem lazyStep_isMarkovKernel {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (A : MarkovOp ν) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovKernel (lazyKernel A.kernel ε) := by
  haveI := A.isMarkov
  refine ⟨fun x => ⟨?_⟩⟩
  simp only [lazyKernel, Kernel.coe_mk, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    measure_univ]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]

theorem lazyStep_preserves {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (A : MarkovOp ν) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ν.bind (lazyKernel A.kernel ε) = ν := by
  ext s hs
  rw [Measure.bind_apply hs (lazyKernel A.kernel ε).aemeasurable]
  simp only [lazyKernel, Kernel.coe_mk, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hmd : Measurable (fun x : X => Measure.dirac x s) :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  have hmk : Measurable (fun x : X => A.kernel x s) :=
    (Measure.measurable_coe hs).comp A.kernel.measurable
  rw [lintegral_add_left (hmd.const_mul _), lintegral_const_mul _ hmd, lintegral_const_mul _ hmk]
  have hid : ∫⁻ x, Measure.dirac x s ∂ν = ν s := by
    simp [Measure.dirac_apply' _ hs, lintegral_indicator_one hs]
  have hA : ∫⁻ x, A.kernel x s ∂ν = ν s := by
    rw [← Measure.bind_apply hs A.kernel.aemeasurable, A.preserves]
  rw [hid, hA, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel,
    ENNReal.ofReal_one, one_mul]

theorem lazyStep_op_norm_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (A : MarkovOp ν) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖lazyStep ε A.op‖ ≤ 1 := by
  unfold lazyStep
  calc ‖((1 - ε : ℝ) : ℂ) • (1 : L2Space X ν →L[ℂ] L2Space X ν) + (ε : ℂ) • A.op‖
      ≤ ‖((1 - ε : ℝ) : ℂ) • (1 : L2Space X ν →L[ℂ] L2Space X ν)‖ + ‖(ε : ℂ) • A.op‖ := norm_add_le _ _
    _ = ‖((1 - ε : ℝ) : ℂ)‖ * ‖(1 : L2Space X ν →L[ℂ] L2Space X ν)‖ + ‖(ε : ℂ)‖ * ‖A.op‖ := by
        rw [norm_smul, norm_smul]
    _ ≤ (1 - ε) * 1 + ε * 1 := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hε1),
          Real.norm_of_nonneg hε0]
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · exact A.op_norm_le
    _ = 1 := by ring

theorem lazyStep_op_ae_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (A : MarkovOp ν) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (f : L2Space X ν) :
    (lazyStep ε A.op f : X → ℂ) =ᵐ[ν]
      fun x => ∫ y, (f : X → ℂ) y ∂(lazyKernel A.kernel ε x) := by
  have hmk : IsMarkovKernel A.kernel := A.isMarkov
  let g : X → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfg : (f : X → ℂ) =ᵐ[ν] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_int_ν : Integrable g ν := ((Lp.memLp f).integrable one_le_two).congr hfg
  -- For ν-a.e. x, g =ᵐ[A.kernel x] f and g is integrable w.r.t. A.kernel x
  have hfg_ker : ∀ᵐ x ∂ν, (f : X → ℂ) =ᵐ[A.kernel x] g := by
    have hnull : (ν.bind A.kernel) {y | (f : X → ℂ) y ≠ g y} = 0 := by
      rw [A.preserves]; exact hfg
    have hmeas : MeasurableSet (toMeasurable ν {y | (f : X → ℂ) y ≠ g y}) :=
      measurableSet_toMeasurable _ _
    have hzero : ∫⁻ x, A.kernel x (toMeasurable ν {y | (f : X → ℂ) y ≠ g y}) ∂ν = 0 := by
      rw [← Measure.bind_apply hmeas A.kernel.aemeasurable, A.preserves, measure_toMeasurable]
      exact hfg
    have hae0 := (lintegral_eq_zero_iff ((Measure.measurable_coe hmeas).comp A.kernel.measurable)).mp hzero
    filter_upwards [hae0] with x hx
    exact measure_mono_null (subset_toMeasurable _ _) hx
  have hfg_dir : ∀ᵐ x ∂ν, (f : X → ℂ) =ᵐ[Measure.dirac x] g := by
    let S : Set X := toMeasurable ν {y | (f : X → ℂ) y ≠ g y}
    have hmeas : MeasurableSet S := measurableSet_toMeasurable _ _
    have hzero : ν S = 0 := by
      dsimp only [S]; rw [measure_toMeasurable]; exact hfg
    have hae : ∀ᵐ x ∂ν, x ∉ S := by
      rw [ae_iff]; simpa using hzero
    filter_upwards [hae] with x hx
    change Measure.dirac x {y | ¬ (f : X → ℂ) y = g y} = 0
    exact measure_mono_null (subset_toMeasurable ν {y | (f : X → ℂ) y ≠ g y}) (by
      rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hx])
  have hg_int_ker : ∀ᵐ x ∂ν, Integrable g (A.kernel x) := by
    have hfin : ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ∂(A.kernel x) ∂ν < ⊤ := by
      rw [← Measure.lintegral_bind A.kernel.aemeasurable hg_sm.measurable.enorm.aemeasurable, A.preserves]
      exact hg_int_ν.2
    have hmeas_int : Measurable (fun x => ∫⁻ y, ‖g y‖ₑ ∂(A.kernel x)) :=
      hg_sm.measurable.enorm.lintegral_kernel
    filter_upwards [ae_lt_top hmeas_int hfin.ne] with x hx
    exact ⟨hg_sm.aestronglyMeasurable, hx⟩
  have hadd : (lazyStep ε A.op f : X → ℂ) =ᵐ[ν]
      fun x => ((1 - ε : ℝ) : ℂ) * (f : X → ℂ) x + (ε : ℂ) * (A.op f : X → ℂ) x := by
    have h1 := Lp.coeFn_add (((1 - ε : ℝ) : ℂ) • f) ((ε : ℂ) • A.op f)
    have h2 := Lp.coeFn_smul ((1 - ε : ℝ) : ℂ) f
    have h3 := Lp.coeFn_smul (ε : ℂ) (A.op f)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hdef : lazyStep ε A.op f = ((1 - ε : ℝ) : ℂ) • f + (ε : ℂ) • A.op f := rfl
    rw [hdef, hx1]
    simp only [Pi.add_apply, hx2, hx3, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hadd, A.op_ae_eq f, hfg, hfg_dir, hfg_ker, hg_int_ker] with
      x hx_add hx_A hx_fgx hx_fgd hx_fg hx_intg
  rw [hx_add, hx_A]
  have hg_int_dir : Integrable g (Measure.dirac x) := by
    refine ⟨hg_sm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_dirac' _ hg_sm.measurable.enorm]
    exact enorm_lt_top
  have hμ1 : Integrable g (ENNReal.ofReal (1 - ε) • Measure.dirac x) :=
    hg_int_dir.smul_measure ENNReal.ofReal_ne_top
  have hμ2 : Integrable g (ENNReal.ofReal ε • A.kernel x) :=
    hx_intg.smul_measure ENNReal.ofReal_ne_top
  have hker_eq : ∫ y, (f : X → ℂ) y ∂(lazyKernel A.kernel ε x) =
      ∫ y, g y ∂(lazyKernel A.kernel ε x) := by
    refine integral_congr_ae ?_
    change ∀ᵐ y ∂(ENNReal.ofReal (1 - ε) • Measure.dirac x + ENNReal.ofReal ε • A.kernel x),
      (f : X → ℂ) y = g y
    rw [ae_add_measure_iff]
    refine ⟨ae_iff.mpr ?_, ae_iff.mpr ?_⟩
    · simp [Measure.smul_apply, ae_iff.mp hx_fgd]
    · simp [Measure.smul_apply, ae_iff.mp hx_fg]
  rw [hker_eq]
  change ((1 - ε : ℝ) : ℂ) * (f : X → ℂ) x + (ε : ℂ) * ∫ y, (f : X → ℂ) y ∂A.kernel x =
      ∫ y, g y ∂(ENNReal.ofReal (1 - ε) • Measure.dirac x + ENNReal.ofReal ε • A.kernel x)
  rw [integral_add_measure hμ1 hμ2, integral_smul_measure, integral_smul_measure,
    integral_dirac' g x hg_sm, integral_congr_ae hx_fg, hx_fgx]
  simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε0,
    Complex.real_smul]

/-- Convex combination of the identity Markov kernel and a Markov operator `A` gives a `MarkovOp ν`
with underlying operator `lazyStep ε A.op = (1 - ε) I + ε A.op`. -/
def lazyStepMarkovOp {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    (A : MarkovOp ν) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : MarkovOp ν where
  kernel := lazyKernel A.kernel ε
  isMarkov := lazyStep_isMarkovKernel A hε0 hε1
  preserves := lazyStep_preserves A hε0 hε1
  op := lazyStep ε A.op
  op_norm_le := lazyStep_op_norm_le A hε0 hε1
  op_ae_eq := lazyStep_op_ae_eq A hε0 hε1

/-- For a contraction `A` (`‖A‖ ≤ 1`) and `0 < ε ≤ 1/4`, `B = lazyStep ε A` and `1 + B` are units
in `H →L[ℂ] H`, and their inverses commute with every operator commuting with `A`. -/
theorem lazyStep_isUnit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    IsUnit (lazyStep ε A) ∧ IsUnit ((1 : H →L[ℂ] H) + lazyStep ε A) := by
  have h1A : ‖(1 : H →L[ℂ] H) - A‖ ≤ 2 := by
    calc ‖(1 : H →L[ℂ] H) - A‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖A‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hA
      _ = 2 := by norm_num
  have hB_eq : lazyStep ε A = 1 - (ε : ℂ) • ((1 : H →L[ℂ] H) - A) := by
    ext x
    change ((1 - ε : ℝ) : ℂ) • x + (ε : ℂ) • A x = x - (ε : ℂ) • (x - A x)
    push_cast
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hB_norm : ‖(ε : ℂ) • ((1 : H →L[ℂ] H) - A)‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    nlinarith
  have hB_unit : IsUnit (lazyStep ε A) := by
    rw [hB_eq]
    exact isUnit_one_sub_of_norm_lt_one hB_norm
  have h1B_eq : (1 : H →L[ℂ] H) + lazyStep ε A =
      (2 : ℂ) • (1 - ((ε / 2 : ℝ) : ℂ) • ((1 : H →L[ℂ] H) - A)) := by
    rw [hB_eq]
    ext x
    change x + (x - (ε : ℂ) • (x - A x)) = (2 : ℂ) • (x - ((ε / 2 : ℝ) : ℂ) • (x - A x))
    push_cast
    module
  have h1B_norm : ‖((ε / 2 : ℝ) : ℂ) • ((1 : H →L[ℂ] H) - A)‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have h1B_unit : IsUnit ((1 : H →L[ℂ] H) + lazyStep ε A) := by
    rw [h1B_eq]
    have h2 : IsUnit ((2 : ℂ) • (1 : H →L[ℂ] H)) := by
      refine ⟨⟨(2 : ℂ) • 1, ((2 : ℂ)⁻¹) • 1, ?_, ?_⟩, rfl⟩
      · ext x; simp [smul_smul]
      · ext x; simp [smul_smul]
    have hu := isUnit_one_sub_of_norm_lt_one h1B_norm
    simpa [smul_eq_mul, smul_mul_assoc] using h2.mul hu
  exact ⟨hB_unit, h1B_unit⟩

/-- Operator inequality of Section 11.1 (`L6749-L6763`) via continuous functional calculus:
for self-adjoint `A` with `‖A‖ ≤ 1` and `spectrum ℝ A ⊆ [-1 + δ, 1]` (`0 < δ ≤ 1`),
`ε = δ / 4`, `B = lazyStep ε A`, `uB` the unit `B`, `u1B` the unit `1 + B`, and every `u : H`:
`Re ⟪((1 - A) * (ε⁻¹ • (u1B.inv))) u, u⟫ ≤ (16 / δ^2) * (‖u‖^2 - ‖(A * uB.inv) u‖^2)`. -/
theorem reversible_operator_step_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA_norm : ‖A‖ ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hSpec : SpectrumInIcc A δ)
    (uB : (H →L[ℂ] H)ˣ) (huB : (uB : H →L[ℂ] H) = lazyStep (δ / 4) A)
    (u1B : (H →L[ℂ] H)ˣ) (hu1B : (u1B : H →L[ℂ] H) = 1 + lazyStep (δ / 4) A)
    (u : H) :
    RCLike.re ⟪((1 - A) * (((δ / 4 : ℝ)⁻¹ : ℂ) • (↑u1B⁻¹ : H →L[ℂ] H))) u, u⟫_ℂ
      ≤ (16 / δ ^ 2) * (‖u‖ ^ 2 - ‖(A * (↑uB⁻¹ : H →L[ℂ] H)) u‖ ^ 2) := by
  have hsa : IsSelfAdjoint A := hSpec.1
  set ε : ℝ := δ / 4
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  let bfn : ℝ → ℝ := fun a => 1 - ε + ε * a
  let φ : ℝ → ℝ := fun a =>
    (16 / δ ^ 2) * (1 - a ^ 2 / (bfn a) ^ 2) - (1 - a) / (ε * (1 + bfn a))
  have hb_ne : ∀ a ∈ spectrum ℝ A, bfn a ≠ 0 := fun a ha => by
    have hmem := hSpec.2 ha
    have h := (reversible_scalar_ineq hδ0 hδ1 hmem.1 hmem.2).1
    change (1 / 2 : ℝ) ≤ 1 - δ / 4 + δ / 4 * a at h
    change 1 - δ / 4 + δ / 4 * a ≠ 0
    linarith
  have h1b_ne : ∀ a ∈ spectrum ℝ A, 1 + bfn a ≠ 0 := fun a ha => by
    have hmem := hSpec.2 ha
    have h := (reversible_scalar_ineq hδ0 hδ1 hmem.1 hmem.2).1
    change (1 / 2 : ℝ) ≤ 1 - δ / 4 + δ / 4 * a at h
    change 1 + (1 - δ / 4 + δ / 4 * a) ≠ 0
    linarith
  have hφ_nonneg : ∀ a ∈ spectrum ℝ A, 0 ≤ φ a := fun a ha => by
    have hmem := hSpec.2 ha
    have h := (reversible_scalar_ineq hδ0 hδ1 hmem.1 hmem.2).2
    change (1 - a) / (δ / 4 * (1 + (1 - δ / 4 + δ / 4 * a))) ≤
      (16 / δ ^ 2) * (1 - a ^ 2 / (1 - δ / 4 + δ / 4 * a) ^ 2) at h
    change 0 ≤ (16 / δ ^ 2) * (1 - a ^ 2 / (1 - δ / 4 + δ / 4 * a) ^ 2) -
      (1 - a) / (δ / 4 * (1 + (1 - δ / 4 + δ / 4 * a)))
    linarith
  have hpos : (0 : H →L[ℂ] H) ≤ cfc φ A := cfc_nonneg hφ_nonneg
  have hcb : ContinuousOn bfn (spectrum ℝ A) := by fun_prop
  have hc1b : ContinuousOn (fun a => 1 + bfn a) (spectrum ℝ A) := by fun_prop
  have hcb_inv : ContinuousOn (fun a => (bfn a)⁻¹) (spectrum ℝ A) :=
    ContinuousOn.inv₀ hcb hb_ne
  have hc1b_inv : ContinuousOn (fun a => (1 + bfn a)⁻¹) (spectrum ℝ A) :=
    ContinuousOn.inv₀ hc1b h1b_ne
  have hcfc_b : cfc bfn A = (uB : H →L[ℂ] H) := by
    rw [huB]
    have h1 : cfc bfn A = cfc (fun a : ℝ => (1 - ε) + ε * a) A := rfl
    rw [h1, cfc_add (fun _ => 1 - ε) (fun a => ε * a) (a := A) (by fun_prop) (by fun_prop),
      cfc_const (1 - ε) A, cfc_const_mul ε (fun a : ℝ => a) A (by fun_prop), cfc_id' ℝ A]
    unfold lazyStep
    rw [Algebra.algebraMap_eq_smul_one]
    ext x
    simp [Complex.real_smul]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.coe_smul]
  have hcfc_1b : cfc (fun a => 1 + bfn a) A = (u1B : H →L[ℂ] H) := by
    rw [hu1B, ← huB, ← hcfc_b, cfc_add (fun _ => (1 : ℝ)) bfn (a := A) (by fun_prop) hcb,
      cfc_const (1 : ℝ) A]
    simp [Algebra.algebraMap_eq_smul_one]
  have hcfc_binv : cfc (fun a => (bfn a)⁻¹) A = (↑uB⁻¹ : H →L[ℂ] H) := by
    have hmul : (uB : H →L[ℂ] H) * cfc (fun a => (bfn a)⁻¹) A = 1 := by
      rw [← hcfc_b, ← cfc_mul bfn (fun a => (bfn a)⁻¹) A hcb hcb_inv]
      have heq : Set.EqOn (fun a => bfn a * (bfn a)⁻¹) (fun _ => (1 : ℝ)) (spectrum ℝ A) :=
        fun a ha => mul_inv_cancel₀ (hb_ne a ha)
      rw [cfc_congr heq, cfc_const (1 : ℝ) A]
      simp
    calc cfc (fun a => (bfn a)⁻¹) A = (↑uB⁻¹ : H →L[ℂ] H) * ((uB : H →L[ℂ] H) * cfc (fun a => (bfn a)⁻¹) A) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑uB⁻¹ : H →L[ℂ] H) := by rw [hmul, mul_one]
  have hcfc_1binv : cfc (fun a => (1 + bfn a)⁻¹) A = (↑u1B⁻¹ : H →L[ℂ] H) := by
    have hmul : (u1B : H →L[ℂ] H) * cfc (fun a => (1 + bfn a)⁻¹) A = 1 := by
      rw [← hcfc_1b, ← cfc_mul (fun a => 1 + bfn a) (fun a => (1 + bfn a)⁻¹) A hc1b hc1b_inv]
      have heq : Set.EqOn (fun a => (1 + bfn a) * (1 + bfn a)⁻¹) (fun _ => (1 : ℝ)) (spectrum ℝ A) :=
        fun a ha => mul_inv_cancel₀ (h1b_ne a ha)
      rw [cfc_congr heq, cfc_const (1 : ℝ) A]
      simp
    calc cfc (fun a => (1 + bfn a)⁻¹) A = (↑u1B⁻¹ : H →L[ℂ] H) * ((u1B : H →L[ℂ] H) * cfc (fun a => (1 + bfn a)⁻¹) A) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u1B⁻¹ : H →L[ℂ] H) := by rw [hmul, mul_one]
  have hcfc_ab : cfc (fun a => a * (bfn a)⁻¹) A = A * (↑uB⁻¹ : H →L[ℂ] H) := by
    rw [cfc_mul (fun a => a) (fun a => (bfn a)⁻¹) A continuousOn_id hcb_inv, cfc_id' ℝ A, hcfc_binv]
  have hAB_sa : IsSelfAdjoint (A * (↑uB⁻¹ : H →L[ℂ] H)) := by
    rw [← hcfc_ab]
    exact IsSelfAdjoint.cfc
  have hcfc_φ : cfc φ A =
      (16 / δ ^ 2 : ℝ) • ((1 : H →L[ℂ] H) - (A * (↑uB⁻¹ : H →L[ℂ] H)) * (A * (↑uB⁻¹ : H →L[ℂ] H))) -
      (1 - A) * (((ε⁻¹ : ℝ) : ℂ) • (↑u1B⁻¹ : H →L[ℂ] H)) := by
    have hφ_eq : Set.EqOn φ
        (fun a => (16 / δ ^ 2) * (1 - (a * (bfn a)⁻¹) * (a * (bfn a)⁻¹)) -
          (1 - a) * (ε⁻¹ * (1 + bfn a)⁻¹)) (spectrum ℝ A) := by
      intro a _
      dsimp only [φ]
      simp only [div_eq_mul_inv, mul_inv, sq]
      ring
    rw [cfc_congr hφ_eq]
    have hc_ab : ContinuousOn (fun a => a * (bfn a)⁻¹) (spectrum ℝ A) :=
      continuousOn_id.mul hcb_inv
    rw [cfc_sub (f := fun a => (16 / δ ^ 2) * (1 - (a * (bfn a)⁻¹) * (a * (bfn a)⁻¹)))
        (g := fun a => (1 - a) * (ε⁻¹ * (1 + bfn a)⁻¹)) (a := A)
        (continuousOn_const.mul (continuousOn_const.sub (hc_ab.mul hc_ab)))
        ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.mul hc1b_inv))]
    rw [cfc_const_mul (16 / δ ^ 2) (fun a => 1 - (a * (bfn a)⁻¹) * (a * (bfn a)⁻¹)) A
        (continuousOn_const.sub (hc_ab.mul hc_ab)),
      cfc_sub (f := fun _ => (1 : ℝ)) (g := fun a => (a * (bfn a)⁻¹) * (a * (bfn a)⁻¹)) (a := A)
        continuousOn_const (hc_ab.mul hc_ab),
      cfc_const (1 : ℝ) A, cfc_mul (fun a => a * (bfn a)⁻¹) (fun a => a * (bfn a)⁻¹) A hc_ab hc_ab,
      hcfc_ab]
    rw [cfc_mul (fun a => 1 - a) (fun a => ε⁻¹ * (1 + bfn a)⁻¹) A
        (continuousOn_const.sub continuousOn_id) (continuousOn_const.mul hc1b_inv),
      cfc_sub (f := fun _ => (1 : ℝ)) (g := fun a => a) (a := A) continuousOn_const continuousOn_id,
      cfc_const (1 : ℝ) A, cfc_id' ℝ A,
      cfc_const_mul ε⁻¹ (fun a => (1 + bfn a)⁻¹) A hc1b_inv, hcfc_1binv]
    rw [map_one]
    congr 2
  rw [hcfc_φ] at hpos
  have hre : 0 ≤ RCLike.re ⟪(((16 / δ ^ 2 : ℝ) • ((1 : H →L[ℂ] H) - (A * (↑uB⁻¹ : H →L[ℂ] H)) * (A * (↑uB⁻¹ : H →L[ℂ] H))) -
      (1 - A) * (((ε⁻¹ : ℝ) : ℂ) • (↑u1B⁻¹ : H →L[ℂ] H))) u), u⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_left u
  have hsq : RCLike.re ⟪((A * (↑uB⁻¹ : H →L[ℂ] H)) * (A * (↑uB⁻¹ : H →L[ℂ] H))) u, u⟫_ℂ =
      ‖(A * (↑uB⁻¹ : H →L[ℂ] H)) u‖ ^ 2 := by
    change RCLike.re ⟪(A * (↑uB⁻¹ : H →L[ℂ] H)) ((A * (↑uB⁻¹ : H →L[ℂ] H)) u), u⟫_ℂ = _
    have hadj : ContinuousLinearMap.adjoint (A * (↑uB⁻¹ : H →L[ℂ] H)) = A * (↑uB⁻¹ : H →L[ℂ] H) :=
      hAB_sa
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_self_eq_norm_sq]
  have hsplit : RCLike.re ⟪(((16 / δ ^ 2 : ℝ) • ((1 : H →L[ℂ] H) - (A * (↑uB⁻¹ : H →L[ℂ] H)) * (A * (↑uB⁻¹ : H →L[ℂ] H))) -
      (1 - A) * (((ε⁻¹ : ℝ) : ℂ) • (↑u1B⁻¹ : H →L[ℂ] H))) u), u⟫_ℂ =
      (16 / δ ^ 2) * (‖u‖ ^ 2 - ‖(A * (↑uB⁻¹ : H →L[ℂ] H)) u‖ ^ 2) -
      RCLike.re ⟪((1 - A) * (((ε⁻¹ : ℝ) : ℂ) • (↑u1B⁻¹ : H →L[ℂ] H))) u, u⟫_ℂ := by
    change RCLike.re ⟪(16 / δ ^ 2 : ℝ) • (u - ((A * (↑uB⁻¹ : H →L[ℂ] H)) * (A * (↑uB⁻¹ : H →L[ℂ] H))) u) -
      ((1 - A) * (((ε⁻¹ : ℝ) : ℂ) • (↑u1B⁻¹ : H →L[ℂ] H))) u, u⟫_ℂ = _
    rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, inner_sub_left,
      map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.sub_re]
    simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq, hsq]
  rw [hsplit] at hre
  have hcast : (((δ / 4 : ℝ)⁻¹ : ℝ) : ℂ) = ((δ / 4 : ℝ)⁻¹ : ℂ) := Complex.ofReal_inv (δ / 4)
  change RCLike.re ⟪((1 - A) * (((ε : ℝ)⁻¹ : ℂ) • (↑u1B⁻¹ : H →L[ℂ] H))) u, u⟫_ℂ ≤ _
  rw [← Complex.ofReal_inv ε]
  linarith

/-! ### Helper lemmas for commuting operators, `r`-variation, and finite-horizon representations -/

lemma opProd_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℕ → H →L[ℂ] H) (S : H →L[ℂ] H) (hS : ∀ k, T k * S = S * T k) :
    ∀ n, opProd T n * S = S * opProd T n
  | 0 => by simp [opProd]
  | n + 1 => by
      simp only [opProd, mul_assoc, hS n]
      rw [← mul_assoc (opProd T n) S (T n), opProd_commute T S hS n, mul_assoc]

lemma opProd_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : ℕ → H →L[ℂ] H) (hcomm : ∀ i j, T i * U j = U j * T i) :
    ∀ n, opProd (fun k => T k * U k) n = opProd T n * opProd U n
  | 0 => by simp [opProd]
  | n + 1 => by
      simp only [opProd, opProd_mul T U hcomm n]
      have hcommU : opProd U n * T n = T n * opProd U n :=
        opProd_commute U (T n) (fun k => (hcomm n k).symm) n
      calc opProd T n * opProd U n * (T n * U n)
          = opProd T n * (opProd U n * T n) * U n := by simp only [mul_assoc]
        _ = opProd T n * (T n * opProd U n) * U n := by rw [hcommU]
        _ = opProd T n * T n * (opProd U n * U n) := by simp only [mul_assoc]

lemma opProd_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : ℕ → H →L[ℂ] H) {n : ℕ} (h : ∀ k < n, T k = U k) :
    opProd T n = opProd U n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [opProd]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

lemma opProd_isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ℕ → H →L[ℂ] H) (hsa : ∀ k, IsSelfAdjoint (T k))
    (hcomm : ∀ i j, T i * T j = T j * T i) :
    ∀ n, IsSelfAdjoint (opProd T n)
  | 0 => by simp [opProd, IsSelfAdjoint]
  | n + 1 => by
      simp only [opProd, IsSelfAdjoint, star_mul, (hsa n).star_eq,
        (opProd_isSelfAdjoint T hsa hcomm n).star_eq]
      exact (opProd_commute T (T n) (fun k => hcomm k n) n).symm

lemma unit_inv_commute {R : Type*} [Monoid R] (u : Rˣ) (x : R) (h : (u : R) * x = x * (u : R)) :
    (↑u⁻¹ : R) * x = x * (↑u⁻¹ : R) := by
  calc (↑u⁻¹ : R) * x = (↑u⁻¹ : R) * x * ((u : R) * (↑u⁻¹ : R)) := by rw [Units.mul_inv, mul_one]
    _ = (↑u⁻¹ : R) * (x * (u : R)) * (↑u⁻¹ : R) := by simp only [mul_assoc]
    _ = (↑u⁻¹ : R) * ((u : R) * x) * (↑u⁻¹ : R) := by rw [h]
    _ = ((↑u⁻¹ : R) * (u : R)) * x * (↑u⁻¹ : R) := by simp only [mul_assoc]
    _ = x * (↑u⁻¹ : R) := by rw [Units.inv_mul, one_mul]

lemma isSelfAdjoint_unit_inv {R : Type*} [Monoid R] [StarMul R] (u : Rˣ)
    (hsa : IsSelfAdjoint (u : R)) : IsSelfAdjoint (↑u⁻¹ : R) := by
  change star (↑u⁻¹ : R) = (↑u⁻¹ : R)
  have h1 : (u : R) * star (↑u⁻¹ : R) = 1 := by
    calc (u : R) * star (↑u⁻¹ : R) = star (u : R) * star (↑u⁻¹ : R) := by rw [hsa.star_eq]
      _ = star ((↑u⁻¹ : R) * (u : R)) := (star_mul _ _).symm
      _ = star (1 : R) := by rw [Units.inv_mul]
      _ = 1 := star_one R
  calc star (↑u⁻¹ : R) = (↑u⁻¹ : R) * ((u : R) * star (↑u⁻¹ : R)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : R) := by rw [h1, mul_one]

lemma isSelfAdjoint_lazyStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hsa : IsSelfAdjoint A) (ε : ℝ) :
    IsSelfAdjoint (lazyStep ε A) := by
  unfold lazyStep
  change star (((1 - ε : ℝ) : ℂ) • (1 : H →L[ℂ] H) + (ε : ℂ) • A) = _
  rw [star_add, star_smul, star_smul, star_one, hsa.star_eq, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]

lemma lazyStep_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A S : H →L[ℂ] H} (h : A * S = S * A) (ε : ℝ) :
    lazyStep ε A * S = S * lazyStep ε A := by
  unfold lazyStep
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, h]

/-- Orthogonality and telescoping of a sum of vectors in the increments `E_j - E_{j+1}` of a
finite reverse martingale projection family. -/
lemma reverse_martingale_increment_ortho {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : ℕ} (E : Fin (N + 1) → H →L[ℂ] H)
    (hsa : ∀ n, IsSelfAdjoint (E n)) (hidem : ∀ n, E n * E n = E n)
    (hnest : ∀ {m n}, m ≤ n → E m * E n = E n ∧ E n * E m = E n)
    (v : Fin N → H) (hv : ∀ j : Fin N, (E j.castSucc - E j.succ) (v j) = v j) :
    (‖∑ j : Fin N, v j‖ ^ 2 = ∑ j : Fin N, ‖v j‖ ^ 2) ∧
    (∀ n : Fin (N + 1),
      (∑ j : Fin N, v j) - E n (∑ j : Fin N, v j) =
        ∑ j : Fin N with j.1 < n.1, v j) := by
  have hortho : ∀ i j : Fin N, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    have hlt : ∀ a b : Fin N, a < b → ⟪v a, v b⟫_ℂ = 0 := by
      intro a b hab
      have hprod : (E a.castSucc - E a.succ) * (E b.castSucc - E b.succ) = 0 := by
        have h1 : a.castSucc ≤ b.castSucc := Fin.le_def.mpr hab.le
        have h2 : a.castSucc ≤ b.succ := Fin.le_def.mpr (Nat.le_succ_of_le hab.le)
        have h3 : a.succ ≤ b.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hab)
        have h4 : a.succ ≤ b.succ := Fin.le_def.mpr (Nat.succ_le_succ hab.le)
        rw [sub_mul, mul_sub, mul_sub, (hnest h1).1, (hnest h2).1, (hnest h3).1, (hnest h4).1]
        abel
      have hadj : ContinuousLinearMap.adjoint (E a.castSucc - E a.succ) = E a.castSucc - E a.succ := by
        rw [map_sub]
        exact congrArg₂ (· - ·) (hsa a.castSucc) (hsa a.succ)
      calc ⟪v a, v b⟫_ℂ = ⟪(E a.castSucc - E a.succ) (v a), (E b.castSucc - E b.succ) (v b)⟫_ℂ := by
            rw [hv a, hv b]
        _ = ⟪v a, (ContinuousLinearMap.adjoint (E a.castSucc - E a.succ)) ((E b.castSucc - E b.succ) (v b))⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪v a, ((E a.castSucc - E a.succ) * (E b.castSucc - E b.succ)) (v b)⟫_ℂ := by
            rw [hadj]; rfl
        _ = 0 := by rw [hprod]; simp
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [← inner_conj_symm, hlt j i h, map_zero]
  have hnorm_sq : ‖∑ j : Fin N, v j‖ ^ 2 = ∑ j : Fin N, ‖v j‖ ^ 2 := by
    have hinner : ⟪∑ j : Fin N, v j, ∑ j : Fin N, v j⟫_ℂ =
        ∑ j : Fin N, ⟪v j, v j⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · intro j _ hji; exact hortho i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hre := congrArg RCLike.re hinner
    simp only [inner_self_eq_norm_sq, map_sum] at hre
    exact hre
  refine ⟨hnorm_sq, fun n => ?_⟩
  have hE_v : ∀ j : Fin N, E n (v j) = if j.1 < n.1 then 0 else v j := fun j => by
    rw [← hv j]
    change (E n * (E j.castSucc - E j.succ)) (v j) = _
    rw [mul_sub]
    split_ifs with hjn
    · have h1 : j.castSucc ≤ n := Fin.le_def.mpr hjn.le
      have h2 : j.succ ≤ n := Fin.le_def.mpr (Nat.succ_le_of_lt hjn)
      rw [(hnest h1).2, (hnest h2).2, sub_self]
      simp
    · push Not at hjn
      have h1 : n ≤ j.castSucc := Fin.le_def.mpr hjn
      have h2 : n ≤ j.succ := Fin.le_def.mpr (Nat.le_succ_of_le hjn)
      rw [(hnest h1).1, (hnest h2).1]
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc ∑ j : Fin N, (v j - E n (v j))
      = ∑ j : Fin N, if j.1 < n.1 then v j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hE_v j]
          split_ifs <;> simp
    _ = ∑ j : Fin N with j.1 < n.1, v j := by
          rw [Finset.sum_filter]

lemma rVariationOn_add_const {E : Type*} [NormedAddCommGroup E] (r : ℝ)
    (u : ℕ → E) (c : E) (S : Set ℕ) :
    rVariationOn r (fun n => c + u n) S = rVariationOn r u S := by
  unfold rVariationOn
  congr 1; funext l; congr 1; funext ch
  congr 2; refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_add_left_eq_sub]

lemma rVariationOn_congr {E : Type*} [NormedAddCommGroup E] (r : ℝ)
    {u v : ℕ → E} {S : Set ℕ} (h : ∀ n ∈ S, u n = v n) :
    rVariationOn r u S = rVariationOn r v S := by
  unfold rVariationOn
  congr 1; funext l; congr 1; funext ch
  congr 2; refine Finset.sum_congr rfl fun j _ => ?_
  rw [h _ (ch.mem j.succ), h _ (ch.mem j.castSucc)]

lemma rVariation_eq_iSup_rVariationFin {E : Type*} [NormedAddCommGroup E] (r : ℝ) (u : ℕ → E) :
    rVariation r u = ⨆ N : ℕ, rVariationFin r u N := by
  apply le_antisymm
  · unfold rVariation rVariationOn
    refine iSup_le fun l => iSup_le fun ch => ?_
    set N := ch.idx (Fin.last l)
    have hmem : ∀ j : Fin (l + 1), ch.idx j ∈ Set.Iic N := fun j =>
      ch.strictMono.monotone (Fin.le_last j)
    let ch' : IncChain (Set.Iic N) l := ⟨ch.idx, hmem, ch.strictMono⟩
    exact le_iSup_of_le N (le_iSup_of_le l (le_iSup_of_le ch' le_rfl))
  · refine iSup_le fun N => ?_
    unfold rVariationFin rVariation rVariationOn
    refine iSup_le fun l => iSup_le fun ch => ?_
    let ch' : IncChain Set.univ l := ⟨ch.idx, fun _ => trivial, ch.strictMono⟩
    exact le_iSup_of_le l (le_iSup_of_le ch' le_rfl)

lemma rVariationFin_mono {E : Type*} [NormedAddCommGroup E] (r : ℝ) (u : ℕ → E) :
    Monotone (rVariationFin r u) := by
  intro M N hMN
  unfold rVariationFin rVariationOn
  refine iSup_le fun l => iSup_le fun ch => ?_
  let ch' : IncChain (Set.Iic N) l := ⟨ch.idx, fun j => le_trans (ch.mem j) hMN, ch.strictMono⟩
  exact le_iSup_of_le l (le_iSup_of_le ch' le_rfl)

lemma cauchySeq_of_rVariation_lt_top {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    {u : ℕ → E} (hfin : rVariation r u < ⊤) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  -- Inductively build strictly increasing sequence `t : ℕ → ℕ` with `dist (u (t (k+1))) (u (t k)) ≥ ε/2`
  have hstep : ∀ M : ℕ, ∃ m > M, ε / 2 ≤ ‖u m - u M‖ := fun M => by
    rcases hbad M with ⟨a, ha, b, hb, hab⟩
    rw [dist_eq_norm] at hab
    by_cases h1 : ε / 2 ≤ ‖u a - u M‖
    · have ha_gt : M < a := lt_of_le_of_ne ha (by
        rintro rfl; simp at h1; linarith)
      exact ⟨a, ha_gt, h1⟩
    · have h2 : ε / 2 ≤ ‖u b - u M‖ := by
        have htri : ‖u a - u b‖ ≤ ‖u a - u M‖ + ‖u b - u M‖ := by
          calc ‖u a - u b‖ = ‖(u a - u M) - (u b - u M)‖ := by abel_nf
            _ ≤ ‖u a - u M‖ + ‖u b - u M‖ := norm_sub_le _ _
        linarith
      have hb_gt : M < b := lt_of_le_of_ne hb (by
        rintro rfl; simp at h2; linarith)
      exact ⟨b, hb_gt, h2⟩
  choose nxt hnxt_gt hnxt_norm using hstep
  let t : ℕ → ℕ := Nat.rec 0 (fun _ prev => nxt prev)
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ fun k => hnxt_gt (t k)
  have ht_step : ∀ k : ℕ, ε / 2 ≤ ‖u (t (k + 1)) - u (t k)‖ := fun k => hnxt_norm (t k)
  -- For any `l : ℕ`, `rVariation r u ≥ ENNReal.ofReal ((l : ℝ)^(1/r) * (ε/2))`
  have hlb : ∀ l : ℕ, ENNReal.ofReal ((l : ℝ) ^ (1 / r) * (ε / 2)) ≤ rVariation r u := fun l => by
    let ch : IncChain Set.univ l :=
      ⟨fun j => t j.1, fun _ => trivial, fun a b hab => ht_strict hab⟩
    have hsum : (l : ℝ) * (ε / 2) ^ r ≤
        ∑ j : Fin l, ‖u (ch.idx j.succ) - u (ch.idx j.castSucc)‖ ^ r := by
      have hterm : ∀ j : Fin l, (ε / 2) ^ r ≤ ‖u (ch.idx j.succ) - u (ch.idx j.castSucc)‖ ^ r :=
        fun j => Real.rpow_le_rpow (by positivity) (ht_step j.1) hr.le
      calc (l : ℝ) * (ε / 2) ^ r = ∑ _j : Fin l, (ε / 2) ^ r := by simp
        _ ≤ ∑ j : Fin l, ‖u (ch.idx j.succ) - u (ch.idx j.castSucc)‖ ^ r :=
            Finset.sum_le_sum fun j _ => hterm j
    have hpow : (l : ℝ) ^ (1 / r) * (ε / 2) ≤
        (∑ j : Fin l, ‖u (ch.idx j.succ) - u (ch.idx j.castSucc)‖ ^ r) ^ (1 / r) := by
      have h1 : ((l : ℝ) * (ε / 2) ^ r) ^ (1 / r) = (l : ℝ) ^ (1 / r) * (ε / 2) := by
        rw [Real.mul_rpow (Nat.cast_nonneg l) (Real.rpow_nonneg (by positivity) r),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hsum (by positivity)
    exact (ENNReal.ofReal_le_ofReal hpow).trans
      (le_iSup_of_le l (le_iSup_of_le ch le_rfl))
  -- Choose `l` large enough that `(l : ℝ)^(1/r) * (ε/2) > (rVariation r u).toReal`
  set M := (rVariation r u).toReal
  obtain ⟨l, hl⟩ := exists_nat_gt (((M + 1) / (ε / 2)) ^ r)
  have hl_pos : (0 : ℝ) < (l : ℝ) := lt_of_le_of_lt (by positivity) hl
  have hgt : M + 1 < (l : ℝ) ^ (1 / r) * (ε / 2) := by
    have h1 : ((M + 1) / (ε / 2)) = (((M + 1) / (ε / 2)) ^ r) ^ (1 / r) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]
    have h2 : (M + 1) / (ε / 2) < (l : ℝ) ^ (1 / r) := by
      rw [h1]
      exact Real.rpow_lt_rpow (by positivity) hl (by positivity)
    exact (div_lt_iff₀ (by positivity)).mp h2
  have hcontra := ENNReal.toReal_mono hfin.ne (hlb l)
  rw [ENNReal.toReal_ofReal (by positivity)] at hcontra
  linarith

lemma iSup_rpow_two {ι : Type*} (f : ι → ℝ≥0∞) :
    (⨆ i, f i) ^ (2 : ℝ) = ⨆ i, (f i) ^ (2 : ℝ) := by
  apply le_antisymm
  · have h1 : ⨆ i, f i ≤ (⨆ i, (f i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      refine iSup_le fun i => ?_
      calc f i = ((f i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul]; norm_num
        _ ≤ (⨆ j, (f j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (le_iSup (fun j => (f j) ^ (2 : ℝ)) i) (by norm_num)
    calc (⨆ i, f i) ^ (2 : ℝ) ≤ ((⨆ i, (f i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 (by norm_num)
      _ = ⨆ i, (f i) ^ (2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
  · exact iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup f i) (by norm_num)

lemma l2_norm_eq_ofReal {X : Type*} [MeasurableSpace X] {ν : Measure X} (f : L2Space X ν) :
    (∫⁻ x, (ENNReal.ofReal ‖(f : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖f‖ := by
  have h1 : eLpNorm (f : X → ℂ) 2 ν = ENNReal.ofReal ‖f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [← h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1; refine lintegral_congr fun x => ?_
  rw [enorm_eq_nnnorm, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

lemma l2_triangle_ennreal {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫⁻ x, (ENNReal.ofReal (f x + g x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, (ENNReal.ofReal (f x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
      (∫⁻ x, (ENNReal.ofReal (g x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  have hconv : ∀ (h : X → ℝ), AEMeasurable h ν → (∀ x, 0 ≤ h x) →
      (∫⁻ x, (ENNReal.ofReal (h x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = eLpNorm h 2 ν := fun h hm hh => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1; refine lintegral_congr fun x => ?_
    rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg (hh x)]
  rw [hconv (fun x => f x + g x) (hf.add hg) (fun x => add_nonneg (hf0 x) (hg0 x)),
    hconv f hf hf0, hconv g hg hg0]
  exact eLpNorm_add_le one_le_two

lemma sum_range_sub_succ (a : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (a k - a (k + 1)) = a 0 - a N := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma max_bound_fin_of_rep {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (M : MartingaleMaxVarInput.{u})
    (P : ℕ → L2Space X ν) (f : L2Space X ν) {K : ℝ} (hK : 0 ≤ K)
    (N : ℕ) (B : Fin N → MarkovOp ν)
    (D : RotaPathDilation ν N (fun j => (B j).op)) (Z : L2Space D.Ω D.ℙ)
    (hZ : ‖Z‖ ≤ K * ‖f‖)
    (hPn : ∀ n : Fin (N + 1),
      P n.1 = f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z)) :
    (∫⁻ x, (⨆ n : Fin (N + 1), ENNReal.ofReal ‖(P n.1 : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 + 3 * K) * ‖f‖) := by
  have hJ_norm : ‖D.J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    rw [one_mul, D.J_isometry g]
  have hJstar_Z : ‖ContinuousLinearMap.adjoint D.J Z‖ ≤ ‖Z‖ := by
    calc ‖ContinuousLinearMap.adjoint D.J Z‖
        ≤ ‖ContinuousLinearMap.adjoint D.J‖ * ‖Z‖ := (ContinuousLinearMap.adjoint D.J).le_opNorm Z
      _ = ‖D.J‖ * ‖Z‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * ‖Z‖ := by gcongr
      _ = ‖Z‖ := one_mul _
  have hae : ∀ᵐ x ∂ν, ∀ n : Fin (N + 1),
      (P n.1 : X → ℂ) x = (f : X → ℂ) x - (ContinuousLinearMap.adjoint D.J Z : X → ℂ) x +
        (ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x := by
    rw [ae_all_iff]
    intro n
    have h1 : (P n.1 : X → ℂ) =ᵐ[ν]
        ((f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z) :
          L2Space X ν) : X → ℂ) := by rw [hPn n]
    have h2 := Lp.coeFn_add (f - ContinuousLinearMap.adjoint D.J Z)
      (ContinuousLinearMap.adjoint D.J (D.E n Z))
    have h3 := Lp.coeFn_sub f (ContinuousLinearMap.adjoint D.J Z)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.add_apply, hx3, Pi.sub_apply]
  let g_sup : X → ℝ := fun x =>
    (Finset.univ : Finset (Fin (N + 1))).sup' Finset.univ_nonempty
      fun n => ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖
  have hg_sup_nn : ∀ x, 0 ≤ g_sup x := fun x =>
    le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun n : Fin (N + 1) =>
        ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖) (Finset.mem_univ 0))
  have hg_sup_ofReal : ∀ x, ENNReal.ofReal (g_sup x) =
      ⨆ n : Fin (N + 1), ENNReal.ofReal ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖ := by
    intro x
    apply le_antisymm
    · rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun n : Fin (N + 1) => ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖) with
        ⟨n0, _, hn0⟩
      rw [show g_sup x = ‖(ContinuousLinearMap.adjoint D.J (D.E n0 Z) : X → ℂ) x‖ from hn0]
      exact le_iSup (fun n : Fin (N + 1) =>
        ENNReal.ofReal ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖) n0
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      exact Finset.le_sup' (f := fun n : Fin (N + 1) =>
        ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖) (Finset.mem_univ n)
  have hg_sup_am : AEMeasurable g_sup ν := by
    have : AEMeasurable (fun x => ENNReal.ofReal (g_sup x)) ν := by
      simp_rw [hg_sup_ofReal]
      exact AEMeasurable.iSup fun n =>
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable _).norm.aemeasurable
    simpa [ENNReal.toReal_ofReal (hg_sup_nn _)] using this.ennreal_toReal
  have hpw : ∀ᵐ x ∂ν,
      ⨆ n : Fin (N + 1), ENNReal.ofReal ‖(P n.1 : X → ℂ) x‖ ≤
        ENNReal.ofReal ((‖(f : X → ℂ) x‖ + ‖(ContinuousLinearMap.adjoint D.J Z : X → ℂ) x‖) + g_sup x) := by
    filter_upwards [hae] with x hx
    refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    rw [hx n]
    have htri1 : ‖(f : X → ℂ) x - (ContinuousLinearMap.adjoint D.J Z : X → ℂ) x +
          (ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖ ≤
        ‖(f : X → ℂ) x - (ContinuousLinearMap.adjoint D.J Z : X → ℂ) x‖ +
          ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖ := norm_add_le _ _
    have htri2 : ‖(f : X → ℂ) x - (ContinuousLinearMap.adjoint D.J Z : X → ℂ) x‖ ≤
        ‖(f : X → ℂ) x‖ + ‖(ContinuousLinearMap.adjoint D.J Z : X → ℂ) x‖ := norm_sub_le _ _
    have hle3 : ‖(ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x‖ ≤ g_sup x :=
      Finset.le_sup' (f := fun m : Fin (N + 1) =>
        ‖(ContinuousLinearMap.adjoint D.J (D.E m Z) : X → ℂ) x‖) (Finset.mem_univ n)
    linarith
  have hstep1 : (∫⁻ x, (⨆ n : Fin (N + 1), ENNReal.ofReal ‖(P n.1 : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, (ENNReal.ofReal ((‖(f : X → ℂ) x‖ + ‖(ContinuousLinearMap.adjoint D.J Z : X → ℂ) x‖) + g_sup x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [hpw] with x hx
    exact ENNReal.rpow_le_rpow hx (by norm_num)
  have hf_am : AEMeasurable (fun x => ‖(f : X → ℂ) x‖) ν :=
    (Lp.aestronglyMeasurable f).norm.aemeasurable
  have hJZ_am : AEMeasurable (fun x => ‖(ContinuousLinearMap.adjoint D.J Z : X → ℂ) x‖) ν :=
    (Lp.aestronglyMeasurable _).norm.aemeasurable
  have htri1 := l2_triangle_ennreal (hf_am.add hJZ_am) hg_sup_am
    (fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)) hg_sup_nn
  have htri2 := l2_triangle_ennreal hf_am hJZ_am
    (fun x => norm_nonneg _) (fun x => norm_nonneg _)
  have hdoob : (∫⁻ x, (ENNReal.ofReal (g_sup x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      2 * ENNReal.ofReal ‖Z‖ := by
    simp_rw [hg_sup_ofReal]
    exact (D.jensen_sup (fun n => D.E n Z)).trans
      (M.doob_l2 D.ℙ N D.E D.E_selfAdjoint D.E_idempotent D.E_nested Z)
  have hcomb_eq : ENNReal.ofReal ‖f‖ + ENNReal.ofReal (K * ‖f‖) + 2 * ENNReal.ofReal (K * ‖f‖) =
      ENNReal.ofReal ((1 + 3 * K) * ‖f‖) := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h2m : (2 : ℝ≥0∞) * ENNReal.ofReal (K * ‖f‖) = ENNReal.ofReal (2 * (K * ‖f‖)) :=
      (congrArg (· * ENNReal.ofReal (K * ‖f‖)) h2eq).trans (ENNReal.ofReal_mul (by norm_num)).symm
    rw [h2m, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  calc (∫⁻ x, (⨆ n : Fin (N + 1), ENNReal.ofReal ‖(P n.1 : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ x, (ENNReal.ofReal (‖(f : X → ℂ) x‖)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
        (∫⁻ x, (ENNReal.ofReal ‖(ContinuousLinearMap.adjoint D.J Z : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
        (∫⁻ x, (ENNReal.ofReal (g_sup x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        hstep1.trans (htri1.trans (add_le_add htri2 le_rfl))
    _ = ENNReal.ofReal ‖f‖ + ENNReal.ofReal ‖ContinuousLinearMap.adjoint D.J Z‖ +
        (∫⁻ x, (ENNReal.ofReal (g_sup x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        rw [l2_norm_eq_ofReal f, l2_norm_eq_ofReal (ContinuousLinearMap.adjoint D.J Z)]
    _ ≤ ENNReal.ofReal ‖f‖ + ENNReal.ofReal ‖Z‖ + 2 * ENNReal.ofReal ‖Z‖ :=
        add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hJstar_Z)) hdoob
    _ ≤ ENNReal.ofReal ‖f‖ + ENNReal.ofReal (K * ‖f‖) + 2 * ENNReal.ofReal (K * ‖f‖) :=
        add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hZ))
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal hZ) 2)
    _ = ENNReal.ofReal ((1 + 3 * K) * ‖f‖) := hcomb_eq

lemma lintegral_iSup_nat_rpow_two_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (a : ℕ → X → ℝ≥0∞) (ha : ∀ n, AEMeasurable (a n) ν) (C : ℝ≥0∞)
    (hfin : ∀ N : ℕ, (∫⁻ x, (⨆ n : Fin (N + 1), a n.1 x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤ C) :
    (∫⁻ x, (⨆ n : ℕ, a n x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤ C := by
  let G : ℕ → X → ℝ≥0∞ := fun N x => (⨆ n : Fin (N + 1), a n.1 x) ^ (2 : ℝ)
  have heq_sup : ∀ x : X, (⨆ n : ℕ, a n x) ^ (2 : ℝ) = ⨆ N : ℕ, G N x := fun x => by
    rw [← iSup_rpow_two]
    congr 1
    apply le_antisymm
    · refine iSup_le fun n => le_iSup_of_le n (le_iSup_of_le ⟨n, Nat.lt_succ_self n⟩ le_rfl)
    · refine iSup_le fun N => iSup_le fun n => le_iSup (fun k : ℕ => a k x) n.1
  have hmon : ∀ᵐ x ∂ν, Monotone (fun N : ℕ => G N x) :=
    Filter.Eventually.of_forall fun x M N hMN => by
      refine ENNReal.rpow_le_rpow (iSup_le fun n => ?_) (by norm_num)
      exact le_iSup_of_le ⟨n.1, Nat.lt_of_lt_of_le n.2 (Nat.add_le_add_right hMN 1)⟩ le_rfl
  have ham : ∀ N : ℕ, AEMeasurable (G N) ν := fun N =>
    (AEMeasurable.iSup fun (n : Fin (N + 1)) => ha n.1).pow_const (2 : ℝ)
  have hlin : ∫⁻ x, (⨆ n : ℕ, a n x) ^ (2 : ℝ) ∂ν ≤ C ^ (2 : ℝ) := by
    rw [lintegral_congr heq_sup, lintegral_iSup' ham hmon]
    refine iSup_le fun N => ?_
    have hN := ENNReal.rpow_le_rpow (hfin N) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hN
    exact hN
  calc (∫⁻ x, (⨆ n : ℕ, a n x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ (C ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hlin (by norm_num)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

lemma max_bound_of_finite_rep {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (M : MartingaleMaxVarInput.{u})
    (P : ℕ → L2Space X ν) (f : L2Space X ν) {K : ℝ} (hK : 0 ≤ K)
    (hrep : ∀ N : ℕ, ∃ (B : Fin N → MarkovOp ν)
      (D : RotaPathDilation ν N (fun j => (B j).op)) (Z : L2Space D.Ω D.ℙ),
      ‖Z‖ ≤ K * ‖f‖ ∧
      ∀ n : Fin (N + 1),
        P n.1 = f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z)) :
    (∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 + 3 * K) * ‖f‖) :=
  lintegral_iSup_nat_rpow_two_le (fun n x => ENNReal.ofReal ‖(P n : X → ℂ) x‖)
    (fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable (P n)).norm.aemeasurable)
    (ENNReal.ofReal ((1 + 3 * K) * ‖f‖))
    (fun N => by
      rcases hrep N with ⟨B, D, Z, hZ, hPn⟩
      exact max_bound_fin_of_rep M P f hK N B D Z hZ hPn)

lemma rvar_bound_of_finite_rep {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (M : MartingaleMaxVarInput.{u})
    (P : ℕ → L2Space X ν) (f : L2Space X ν) {K : ℝ} (hK : 0 ≤ K)
    (hrep : ∀ N : ℕ, ∃ (B : Fin N → MarkovOp ν)
      (D : RotaPathDilation ν N (fun j => (B j).op)) (Z : L2Space D.Ω D.ℙ),
      ‖Z‖ ≤ K * ‖f‖ ∧
      ∀ n : Fin (N + 1),
        P n.1 = f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z))
    {r : ℝ} (hr : 2 < r) :
    (∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖) := by
  have hfin : ∀ N : ℕ,
      (∫⁻ x, (rVariationFin r (fun n => (P n : X → ℂ) x) N) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖) := fun N => by
    rcases hrep N with ⟨B, D, Z, hZ, hPn⟩
    have hae : ∀ᵐ x ∂ν, ∀ n : Fin (N + 1),
        (P n.1 : X → ℂ) x = ((f - ContinuousLinearMap.adjoint D.J Z : L2Space X ν) : X → ℂ) x +
          (ContinuousLinearMap.adjoint D.J (D.E n Z) : X → ℂ) x := by
      rw [ae_all_iff]
      intro n
      have h1 : (P n.1 : X → ℂ) =ᵐ[ν]
          ((f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z) :
            L2Space X ν) : X → ℂ) := by rw [hPn n]
      have h2 := Lp.coeFn_add (f - ContinuousLinearMap.adjoint D.J Z)
        (ContinuousLinearMap.adjoint D.J (D.E n Z))
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2, Pi.add_apply]
    have hcongr_ae : ∀ᵐ x ∂ν,
        rVariationFin r (fun n => (P n : X → ℂ) x) N =
          rVariationFin r (fun n => if h : n ≤ N then
            (ContinuousLinearMap.adjoint D.J (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z) : X → ℂ) x else 0) N := by
      filter_upwards [hae] with x hx
      unfold rVariationFin
      rw [← rVariationOn_add_const r
        (fun n => if h : n ≤ N then
          (ContinuousLinearMap.adjoint D.J (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z) : X → ℂ) x else 0)
        (((f - ContinuousLinearMap.adjoint D.J Z : L2Space X ν) : X → ℂ) x)]
      refine rVariationOn_congr r fun n hn => ?_
      have hn' : n ≤ N := hn
      simp only [dif_pos hn']
      exact hx ⟨n, Nat.lt_succ_of_le hn'⟩
    have hlint_eq : ∫⁻ x, (rVariationFin r (fun n => (P n : X → ℂ) x) N) ^ (2 : ℝ) ∂ν =
        ∫⁻ x, (rVariationFin r (fun n => if h : n ≤ N then
          (ContinuousLinearMap.adjoint D.J (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z) : X → ℂ) x else 0) N) ^ (2 : ℝ) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcongr_ae] with x hx; rw [hx]
    rw [hlint_eq]
    calc (∫⁻ x, (rVariationFin r (fun n => if h : n ≤ N then
            (ContinuousLinearMap.adjoint D.J (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z) : X → ℂ) x else 0) N) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ (∫⁻ ω, (rVariationFin r (fun n => if h : n ≤ N then
            (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0) N) ^ (2 : ℝ) ∂D.ℙ) ^ (1 / 2 : ℝ) :=
          D.jensen_rVar r (by linarith) (fun n => D.E n Z)
      _ ≤ ENNReal.ofReal (M.C_lep * Real.sqrt (r / (r - 2)) * ‖Z‖) :=
          M.lepingle_l2 D.ℙ N D.E D.E_selfAdjoint D.E_idempotent D.E_nested r hr Z
      _ ≤ ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : M.C_lep * Real.sqrt (r / (r - 2)) * ‖Z‖ ≤
              M.C_lep * Real.sqrt (r / (r - 2)) * (K * ‖f‖) := by
            have := M.hC_lep
            gcongr
          linarith
  have hcount : ∀ (N l : ℕ), Countable (IncChain (Set.Iic N) l) := fun N l =>
    Function.Injective.countable (f := fun c : IncChain (Set.Iic N) l => c.idx)
      (fun c1 c2 h => by cases c1; cases c2; simpa using h)
  have ham : ∀ N : ℕ, AEMeasurable (fun x : X =>
      (rVariationFin r (fun n => (P n : X → ℂ) x) N) ^ (2 : ℝ)) ν := fun N => by
    refine AEMeasurable.pow_const ?_ (2 : ℝ)
    unfold rVariationFin rVariationOn
    refine AEMeasurable.iSup fun l => ?_
    haveI := hcount N l
    refine AEMeasurable.iSup fun ch => ?_
    refine ENNReal.continuous_ofReal.measurable.comp_aemeasurable ?_
    refine AEMeasurable.pow_const ?_ (1 / r)
    refine Finset.aemeasurable_fun_sum Finset.univ fun j _ => ?_
    exact (((Lp.aestronglyMeasurable (P (ch.idx j.succ))).sub
      (Lp.aestronglyMeasurable (P (ch.idx j.castSucc)))).norm.aemeasurable).pow_const r
  have hmon : ∀ᵐ x ∂ν, Monotone (fun N : ℕ =>
      (rVariationFin r (fun n => (P n : X → ℂ) x) N) ^ (2 : ℝ)) :=
    Filter.Eventually.of_forall fun x M N hMN =>
      ENNReal.rpow_le_rpow (rVariationFin_mono r (fun n => (P n : X → ℂ) x) hMN) (by norm_num)
  have hlin : ∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν ≤
      (ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖)) ^ (2 : ℝ) := by
    have heq : ∀ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) =
        ⨆ N : ℕ, (rVariationFin r (fun n => (P n : X → ℂ) x) N) ^ (2 : ℝ) := fun x => by
      rw [rVariation_eq_iSup_rVariationFin, iSup_rpow_two]
    simp_rw [heq]
    rw [lintegral_iSup' ham hmon]
    refine iSup_le fun N => ?_
    have hN := ENNReal.rpow_le_rpow (hfin N) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hN
    exact hN
  calc (∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ((ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlin (by norm_num)
    _ = ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖) := by
        rw [← ENNReal.rpow_mul]; norm_num

lemma ae_l2_conv_of_max_rvar {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (P : ℕ → L2Space X ν) {Cmax Cvar : ℝ}
    (hmax : (∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal Cmax)
    (hrvar3 : (∫⁻ x, (rVariation 3 (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal Cvar) :
    (∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 L)) ∧
    (∃ g : L2Space X ν, Tendsto P atTop (𝓝 g)) := by
  have hP_am : ∀ n : ℕ, AEMeasurable (fun x => ‖(P n : X → ℂ) x‖) ν := fun n =>
    (Lp.aestronglyMeasurable (P n)).norm.aemeasurable
  have hae_conv : ∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 L) := by
    have h3_sq : ∫⁻ x, (rVariation 3 (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν < ⊤ := by
      have hpow := ENNReal.rpow_le_rpow hrvar3 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
      exact lt_of_le_of_lt hpow (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    have hcount : ∀ (N l : ℕ), Countable (IncChain (Set.Iic N) l) := fun N l =>
      Function.Injective.countable (f := fun c : IncChain (Set.Iic N) l => c.idx)
        (fun c1 c2 h => by cases c1; cases c2; simpa using h)
    have ham3_fin : ∀ N : ℕ, AEMeasurable (fun x => rVariationFin 3 (fun n => (P n : X → ℂ) x) N) ν := fun N => by
      unfold rVariationFin rVariationOn
      refine AEMeasurable.iSup fun l => ?_
      haveI := hcount N l
      refine AEMeasurable.iSup fun ch => ?_
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
          (((Lp.aestronglyMeasurable (P (ch.idx j.succ))).sub
            (Lp.aestronglyMeasurable (P (ch.idx j.castSucc)))).norm.aemeasurable).pow_const 3).pow_const _)
    have ham3 : AEMeasurable (fun x => (rVariation 3 (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ)) ν := by
      refine ((AEMeasurable.iSup ham3_fin).pow_const (2 : ℝ)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← rVariation_eq_iSup_rVariationFin]
    have h3_ae : ∀ᵐ x ∂ν, (rVariation 3 (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) < ⊤ :=
      ae_lt_top' ham3 h3_sq.ne
    filter_upwards [h3_ae] with x hx
    have hfin : rVariation 3 (fun n => (P n : X → ℂ) x) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
      exact lt_irrefl ⊤ hx
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_rVariation_lt_top (by norm_num) hfin)
  refine ⟨hae_conv, ?_⟩
  let g_fun : X → ℂ := fun x => limUnder atTop (fun n => (P n : X → ℂ) x)
  have hlim_ae : ∀ᵐ x ∂ν, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 (g_fun x)) := by
    filter_upwards [hae_conv] with x ⟨L, hL⟩
    have hEq : g_fun x = L := hL.limUnder_eq
    rwa [hEq]
  let bound : X → ℝ := fun x => (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖).toReal
  have hmax_sq_lt : ∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν < ⊤ := by
    have hpow := ENNReal.rpow_le_rpow hmax (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
    exact lt_of_le_of_lt hpow (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hsup_am : AEMeasurable (fun x => ⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ν :=
    AEMeasurable.iSup fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hP_am n)
  have hsup_fin : ∀ᵐ x ∂ν, ⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖ < ⊤ := by
    have hae_sq := ae_lt_top' (hsup_am.pow_const (2 : ℝ)) hmax_sq_lt.ne
    filter_upwards [hae_sq] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
    exact lt_irrefl ⊤ hx
  have hbound_memLp : MemLp bound 2 ν := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hsup_am.ennreal_toReal.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have heq : ∫⁻ x, ‖bound x‖ₑ ^ (2 : ℝ) ∂ν =
        ∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hsup_fin] with x hx
      rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    rw [heq]
    exact hmax_sq_lt.ne
  have hbound_ae : ∀ n : ℕ, ∀ᵐ x ∂ν, ‖(P n : X → ℂ) x‖ ≤ bound x := fun n => by
    filter_upwards [hsup_fin] with x hx
    have hle : ENNReal.ofReal ‖(P n : X → ℂ) x‖ ≤ ⨆ k : ℕ, ENNReal.ofReal ‖(P k : X → ℂ) x‖ :=
      le_iSup (fun k : ℕ => ENNReal.ofReal ‖(P k : X → ℂ) x‖) n
    simpa [bound, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hx.ne hle
  have hg_asm : AEStronglyMeasurable g_fun ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => Lp.aestronglyMeasurable (P n)) hlim_ae
  have hg_bound : ∀ᵐ x ∂ν, ‖g_fun x‖ ≤ bound x := by
    have hall : ∀ᵐ x ∂ν, ∀ n : ℕ, ‖(P n : X → ℂ) x‖ ≤ bound x := ae_all_iff.mpr hbound_ae
    filter_upwards [hlim_ae, hall] with x hlim hb
    exact le_of_tendsto hlim.norm (Filter.Eventually.of_forall hb)
  have hg_memLp : MemLp g_fun 2 ν := hbound_memLp.mono' hg_asm hg_bound
  refine ⟨hg_memLp.toLp g_fun, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff_tendsto : Tendsto (fun n => ∫ x, ‖(P n : X → ℂ) x - g_fun x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have hdom : Integrable (fun x => (2 * bound x) ^ 2) ν := by
      have hsq : Integrable (fun x => (bound x) ^ 2) ν := by
        simpa [Real.norm_of_nonneg ENNReal.toReal_nonneg] using hbound_memLp.integrable_sq
      have heq : (fun x => (2 * bound x) ^ 2) = fun x => 4 * (bound x) ^ 2 := by funext x; ring
      rw [heq]
      exact hsq.const_mul 4
    have hconv := tendsto_integral_of_dominated_convergence (fun x => (2 * bound x) ^ 2)
      (fun n => (((Lp.aestronglyMeasurable (P n)).sub hg_asm).norm.pow 2))
      hdom
      (fun n => by
        filter_upwards [hbound_ae n, hg_bound] with x h1 h2
        change ‖‖(P n : X → ℂ) x - g_fun x‖ ^ 2‖ ≤ (2 * bound x) ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖(P n : X → ℂ) x - g_fun x‖ ≤ 2 * bound x := by
          calc ‖(P n : X → ℂ) x - g_fun x‖ ≤ ‖(P n : X → ℂ) x‖ + ‖g_fun x‖ := norm_sub_le _ _
            _ ≤ bound x + bound x := add_le_add h1 h2
            _ = 2 * bound x := by ring
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2)
      (by
        filter_upwards [hlim_ae] with x hx
        change Tendsto (fun n => ‖(P n : X → ℂ) x - g_fun x‖ ^ 2) atTop (𝓝 (0 : ℝ))
        have h0 : Tendsto (fun n => ‖(P n : X → ℂ) x - g_fun x‖) atTop (𝓝 0) := by
          have := (hx.sub (tendsto_const_nhds (x := g_fun x))).norm
          simpa using this
        simpa using h0.pow 2)
    simpa using hconv
  have hnorm_sq_eq : ∀ n : ℕ, ‖P n - hg_memLp.toLp g_fun‖ ^ 2 =
      ∫ x, ‖(P n : X → ℂ) x - g_fun x‖ ^ 2 ∂ν := fun n => by
    have hin : ⟪P n - hg_memLp.toLp g_fun, P n - hg_memLp.toLp g_fun⟫_ℂ =
        ∫ x, ⟪((P n - hg_memLp.toLp g_fun : L2Space X ν) : X → ℂ) x,
              ((P n - hg_memLp.toLp g_fun : L2Space X ν) : X → ℂ) x⟫_ℂ ∂ν := L2.inner_def _ _
    have hre := congrArg RCLike.re hin
    rw [inner_self_eq_norm_sq] at hre
    rw [hre]
    have hint_c : Integrable (fun x => ⟪((P n - hg_memLp.toLp g_fun : L2Space X ν) : X → ℂ) x,
        ((P n - hg_memLp.toLp g_fun : L2Space X ν) : X → ℂ) x⟫_ℂ) ν := by
      have hsq := (Lp.memLp (P n - hg_memLp.toLp g_fun)).norm.integrable_sq
      refine (hsq.ofReal).congr ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp [RCLike.inner_apply, Complex.conj_mul', Real.norm_of_nonneg (norm_nonneg _)]
    rw [← integral_re hint_c]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (P n) (hg_memLp.toLp g_fun), hg_memLp.coeFn_toLp] with x h1 h2
    rw [inner_self_eq_norm_sq, h1, Pi.sub_apply, h2]
  have hsq_tendsto : Tendsto (fun n => ‖P n - hg_memLp.toLp g_fun‖ ^ 2) atTop (𝓝 0) := by
    simpa only [← hnorm_sq_eq] using hdiff_tendsto
  have hsqrt := hsq_tendsto.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Shared deduction of maximal inequality, `r`-variation bound, a.e. convergence, and `L^2`
convergence from a uniform finite-horizon reverse-martingale representation (`CT:Theorem 1`
and `CT:Theorem 2`). -/
theorem max_var_conv_of_finite_representation {X : Type u} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (M : MartingaleMaxVarInput.{u})
    (P : ℕ → L2Space X ν) (f : L2Space X ν) {K : ℝ} (hK : 0 ≤ K)
    (hrep : ∀ N : ℕ, ∃ (B : Fin N → MarkovOp ν)
      (D : RotaPathDilation ν N (fun j => (B j).op)) (Z : L2Space D.Ω D.ℙ),
      ‖Z‖ ≤ K * ‖f‖ ∧
      ∀ n : Fin (N + 1),
        P n.1 = f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z)) :
    ((∫⁻ x, (⨆ n : ℕ, ENNReal.ofReal ‖(P n : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 + 3 * K) * ‖f‖)) ∧
    (∀ r : ℝ, 2 < r →
      (∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖)) ∧
    (∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (P n : X → ℂ) x) atTop (𝓝 L)) ∧
    (∃ g : L2Space X ν, Tendsto P atTop (𝓝 g)) := by
  have hmax := max_bound_of_finite_rep M P f hK hrep
  have hrvar : ∀ r : ℝ, 2 < r →
      (∫⁻ x, (rVariation r (fun n => (P n : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((K * M.C_lep) * Real.sqrt (r / (r - 2)) * ‖f‖) :=
    fun r hr => rvar_bound_of_finite_rep M P f hK hrep hr
  obtain ⟨hae, hl2⟩ := ae_l2_conv_of_max_rvar P hmax (hrvar 3 (by norm_num))
  exact ⟨hmax, hrvar, hae, hl2⟩

/-- Finite-horizon reverse-martingale representation (`CT:eq:stepsrepresentation`):
for commuting self-adjoint Markov operators `A_0, ..., A_{N-1}` with `SpectrumInIcc (A_j).op δ`,
`0 < δ ≤ 1`, `RotaInput ν`, and `f : L2Space X ν`, there exists a Rota path dilation `D` and
a vector `Z : L2Space D.Ω D.ℙ` such that:
1. `‖Z‖ ≤ (4 / δ) * ‖f‖`
2. For all `n : Fin (N + 1)`, `opProd (fun j => (A j).op) n.1 f = f - J^* Z + J^* (E n Z)`. -/
theorem reversible_finite_representation {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν)
    (A : ℕ → MarkovOp ν) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hspec : ∀ j, SpectrumInIcc (A j).op δ)
    (N : ℕ) (f : L2Space X ν) :
    ∃ (B : Fin N → MarkovOp ν) (D : RotaPathDilation ν N (fun j => (B j).op))
      (Z : L2Space D.Ω D.ℙ),
      ‖Z‖ ≤ (4 / δ) * ‖f‖ ∧
      ∀ n : Fin (N + 1),
        opProd (fun j => (A j).op) n.1 f =
          f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z) := by
  set ε : ℝ := δ / 4
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε14 : ε ≤ 1 / 4 := by dsimp only [ε]; linarith
  have hε1 : ε ≤ 1 := by linarith
  let B : Fin N → MarkovOp ν := fun j => lazyStepMarkovOp (A j.1) hε0.le hε1
  have hB_op : ∀ j : Fin N, (B j).op = lazyStep ε (A j.1).op := fun _ => rfl
  have hB_sa : ∀ j : Fin N, IsSelfAdjoint (B j).op := fun j =>
    isSelfAdjoint_lazyStep (hspec j.1).1 ε
  have hB_comm : ∀ i j : Fin N, (B i).op * (B j).op = (B j).op * (B i).op := fun i j => by
    rw [hB_op i, hB_op j]
    exact lazyStep_commute (lazyStep_commute (hcomm i.1 j.1).symm ε).symm ε
  let D : RotaPathDilation ν N (fun j => (B j).op) := R.dilate N B
  have hrev : ReversibleRotaIdentity D := R.reversible_id N B hB_sa hB_comm
  -- Extract units uB j = (B j).op and u1B j = 1 + (B j).op
  have hunits : ∀ j : Fin N, IsUnit ((B j).op) ∧ IsUnit ((1 : L2Space X ν →L[ℂ] L2Space X ν) + (B j).op) :=
    fun j => lazyStep_isUnit (A j.1).op_norm_le hε0 hε14
  let uB : Fin N → (L2Space X ν →L[ℂ] L2Space X ν)ˣ := fun j => (hunits j).1.unit
  let u1B : Fin N → (L2Space X ν →L[ℂ] L2Space X ν)ˣ := fun j => (hunits j).2.unit
  have huB : ∀ j : Fin N, (uB j : L2Space X ν →L[ℂ] L2Space X ν) = (B j).op := fun j =>
    (hunits j).1.unit_spec
  have hu1B : ∀ j : Fin N, (u1B j : L2Space X ν →L[ℂ] L2Space X ν) = 1 + (B j).op := fun j =>
    (hunits j).2.unit_spec
  -- Auxiliary sequences extended to ℕ (identity for j ≥ N)
  let A' : ℕ → L2Space X ν →L[ℂ] L2Space X ν := fun j => if h : j < N then (A j).op else 1
  let B' : ℕ → L2Space X ν →L[ℂ] L2Space X ν := fun j => if h : j < N then (B ⟨j, h⟩).op else 1
  let Binv : ℕ → L2Space X ν →L[ℂ] L2Space X ν := fun j => if h : j < N then (↑(uB ⟨j, h⟩)⁻¹) else 1
  have hAB_comm : ∀ i j, A' i * B' j = B' j * A' i := fun i j => by
    dsimp only [A', B']
    split_ifs with hi hj
    · exact (lazyStep_commute (hcomm j i) ε).symm
    · simp
    · simp
    · simp
  have hBB_comm : ∀ i j, B' i * B' j = B' j * B' i := fun i j => by
    dsimp only [B']
    split_ifs with hi hj
    · exact hB_comm ⟨i, hi⟩ ⟨j, hj⟩
    · simp
    · simp
    · simp
  have hABinv_comm : ∀ i j, A' i * Binv j = Binv j * A' i := fun i j => by
    dsimp only [Binv]
    split_ifs with hj
    · refine (unit_inv_commute (uB ⟨j, hj⟩) (A' i) ?_).symm
      rw [huB]; have := hAB_comm i j; simpa [B', hj] using this.symm
    · simp
  have hBBinv_comm : ∀ i j, B' i * Binv j = Binv j * B' i := fun i j => by
    dsimp only [Binv]
    split_ifs with hj
    · refine (unit_inv_commute (uB ⟨j, hj⟩) (B' i) ?_).symm
      rw [huB]; have := hBB_comm i j; simpa [B', hj] using this.symm
    · simp
  have hBinvBinv_comm : ∀ i j, Binv i * Binv j = Binv j * Binv i := fun i j => by
    dsimp only [Binv]
    split_ifs with hi hj
    · exact unit_inv_commute (uB ⟨i, hi⟩) (↑(uB ⟨j, hj⟩)⁻¹)
        (by rw [huB]; exact (unit_inv_commute (uB ⟨j, hj⟩) (B ⟨i, hi⟩).op
          (by rw [huB]; exact hB_comm ⟨j, hj⟩ ⟨i, hi⟩)).symm)
    · simp
    · simp
    · simp
  have hBinv_sa : ∀ j, IsSelfAdjoint (Binv j) := fun j => by
    dsimp only [Binv]
    split_ifs with hj
    · exact isSelfAdjoint_unit_inv (uB ⟨j, hj⟩) (by rw [huB]; exact hB_sa ⟨j, hj⟩)
    · simp [IsSelfAdjoint]
  have hB_Binv : ∀ j, B' j * Binv j = 1 := fun j => by
    dsimp only [B', Binv]
    split_ifs with hj
    · rw [← huB ⟨j, hj⟩, Units.mul_inv]
    · simp
  have h1mB2 : ∀ j : Fin N,
      (1 : L2Space X ν →L[ℂ] L2Space X ν) - (B j).op * (B j).op =
        (1 - (A j.1).op) * ((ε : ℂ) • (1 + (B j).op)) := fun j => by
    have h1mB : (1 : L2Space X ν →L[ℂ] L2Space X ν) - (B j).op = (ε : ℂ) • (1 - (A j.1).op) := by
      rw [hB_op j]; unfold lazyStep; apply ContinuousLinearMap.ext; intro x
      change x - (((1 - ε : ℝ) : ℂ) • x + (ε : ℂ) • (A j.1).op x) = (ε : ℂ) • (x - (A j.1).op x)
      push_cast; rw [sub_smul, one_smul, smul_sub]; abel
    have hcomm1 : (1 - (B j).op) * (1 + (B j).op) = 1 - (B j).op * (B j).op := by
      rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul]; abel
    rw [← hcomm1, h1mB, smul_mul_assoc, mul_smul_comm]
  -- Define vectors u_j = ∏_{l < j} (A_l B_l⁻¹) f and g_j = (∏_{l < j} B_l⁻¹) (ε⁻¹ (1 + B_j)⁻¹) u_j
  let u : ℕ → L2Space X ν := fun j => opProd (fun l => A' l * Binv l) j f
  let c1B : Fin N → L2Space X ν →L[ℂ] L2Space X ν := fun j =>
    (((ε : ℝ)⁻¹ : ℂ) • (↑(u1B j)⁻¹ : L2Space X ν →L[ℂ] L2Space X ν))
  let g : Fin N → L2Space X ν := fun j => opProd Binv j.1 (c1B j (u j.1))
  let v : Fin N → L2Space D.Ω D.ℙ := fun j => (D.E j.castSucc - D.E j.succ) (D.J (g j))
  let Z : L2Space D.Ω D.ℙ := ∑ j : Fin N, v j
  have hv_proj : ∀ j : Fin N, (D.E j.castSucc - D.E j.succ) (v j) = v j := fun j => by
    dsimp only [v]
    change ((D.E j.castSucc - D.E j.succ) * (D.E j.castSucc - D.E j.succ)) (D.J (g j)) = _
    have hle : j.castSucc ≤ j.succ := Fin.le_def.mpr (Nat.le_succ j.1)
    have hid : (D.E j.castSucc - D.E j.succ) * (D.E j.castSucc - D.E j.succ) =
        D.E j.castSucc - D.E j.succ := by
      rw [sub_mul, mul_sub, mul_sub, D.E_idempotent, D.E_idempotent,
        (D.E_nested hle).1, (D.E_nested hle).2]
      abel
    rw [hid]
  have hortho := reverse_martingale_increment_ortho D.E D.E_selfAdjoint D.E_idempotent D.E_nested v hv_proj
  -- Compute J^* v_j = P_j f - P_{j+1} f
  have hJEJ_diff : ∀ j : Fin N,
      (ContinuousLinearMap.adjoint D.J).comp ((D.E j.castSucc - D.E j.succ).comp D.J) =
        opProd (fun l => B' l * B' l) j.1 * (1 - (B j).op * (B j).op) := fun j => by
    have h0 := hrev j.castSucc
    have h1 := hrev j.succ
    have hsub : (ContinuousLinearMap.adjoint D.J).comp ((D.E j.castSucc - D.E j.succ).comp D.J) =
        (ContinuousLinearMap.adjoint D.J).comp ((D.E j.castSucc).comp D.J) -
        (ContinuousLinearMap.adjoint D.J).comp ((D.E j.succ).comp D.J) := by
      ext x; simp
    have hcongr_B2 : ∀ n : ℕ,
        opProd (fun l => if h : l < N then (B ⟨l, h⟩).op * (B ⟨l, h⟩).op else 1) n =
          opProd (fun l => B' l * B' l) n := fun n =>
      opProd_congr _ _ fun l _ => by dsimp only [B']; split_ifs <;> simp
    rw [hsub, h0, h1, hcongr_B2, hcongr_B2]
    have h1' : opProd (fun l => B' l * B' l) (j.1 + 1) =
        opProd (fun l => B' l * B' l) j.1 * ((B j).op * (B j).op) := by
      simp [opProd, B', j.2]
    change opProd (fun l => B' l * B' l) j.1 - opProd (fun l => B' l * B' l) (j.1 + 1) = _
    rw [h1', mul_sub, mul_one]
  have hJstar_v : ∀ j : Fin N,
      ContinuousLinearMap.adjoint D.J (v j) =
        opProd (fun l => (A l).op) j.1 f - opProd (fun l => (A l).op) (j.1 + 1) f := fun j => by
    have hstep : ContinuousLinearMap.adjoint D.J (v j) =
        (opProd (fun l => B' l * B' l) j.1 * (1 - (B j).op * (B j).op)) (g j) := by
      have := congrArg (fun T => T (g j)) (hJEJ_diff j)
      simpa [v] using this
    rw [hstep]
    have hprod_B2 : opProd (fun l => B' l * B' l) j.1 = opProd B' j.1 * opProd B' j.1 :=
      opProd_mul B' B' hBB_comm j.1
    have hprod_u : opProd (fun l => A' l * Binv l) j.1 = opProd A' j.1 * opProd Binv j.1 :=
      opProd_mul A' Binv hABinv_comm j.1
    have hBBinv_prod : opProd B' j.1 * opProd Binv j.1 = 1 := by
      rw [← opProd_mul B' Binv hBBinv_comm j.1]
      have h1 : opProd (fun l => B' l * Binv l) j.1 = opProd (fun _ => 1) j.1 :=
        opProd_congr _ _ fun l _ => hB_Binv l
      rw [h1]
      clear h1; induction j.1 with | zero => rfl | succ k ih => simp [opProd, ih]
    have h1B_cancel : (1 - (B j).op * (B j).op) * c1B j = 1 - (A j.1).op := by
      rw [h1mB2 j]
      dsimp only [c1B]
      rw [mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, ← hu1B j, Units.mul_inv]
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
      rw [mul_inv_cancel₀ hε_ne, one_smul, mul_one]
    have hcomm_Binv_1B : (1 - (B j).op * (B j).op) * opProd Binv j.1 =
        opProd Binv j.1 * (1 - (B j).op * (B j).op) := by
      refine (opProd_commute Binv (1 - (B j).op * (B j).op) (fun l => ?_) j.1).symm
      rw [mul_sub, sub_mul, mul_one, one_mul]
      have hl : Binv l * (B j).op = (B j).op * Binv l := by
        have := hBBinv_comm j.1 l
        simpa [B', j.2] using this.symm
      rw [← mul_assoc, hl, mul_assoc, hl, ← mul_assoc]
    have hcomm_A_B : opProd B' j.1 * opProd A' j.1 = opProd A' j.1 * opProd B' j.1 := by
      refine opProd_commute B' (opProd A' j.1) (fun l => ?_) j.1
      exact (opProd_commute A' (B' l) (fun m => hAB_comm m l) j.1).symm
    have hcomm_1A_B : (1 - (A j.1).op) * opProd B' j.1 = opProd B' j.1 * (1 - (A j.1).op) := by
      refine (opProd_commute B' (1 - (A j.1).op) (fun l => ?_) j.1).symm
      rw [mul_sub, sub_mul, mul_one, one_mul]
      have hl := hAB_comm j.1 l
      simpa [A', j.2] using hl.symm
    have hfull : (opProd (fun l => B' l * B' l) j.1 * (1 - (B j).op * (B j).op)) *
        (opProd Binv j.1 * c1B j * opProd (fun l => A' l * Binv l) j.1) =
        opProd A' j.1 * (1 - (A j.1).op) := by
      calc (opProd (fun l => B' l * B' l) j.1 * (1 - (B j).op * (B j).op)) *
            (opProd Binv j.1 * c1B j * opProd (fun l => A' l * Binv l) j.1)
          = (opProd B' j.1 * opProd B' j.1) * ((1 - (B j).op * (B j).op) * opProd Binv j.1) *
            c1B j * (opProd A' j.1 * opProd Binv j.1) := by
            rw [hprod_B2, hprod_u]; simp only [mul_assoc]
        _ = opProd B' j.1 * (opProd B' j.1 * opProd Binv j.1) *
            ((1 - (B j).op * (B j).op) * c1B j) * opProd A' j.1 * opProd Binv j.1 := by
            rw [hcomm_Binv_1B]; simp only [mul_assoc]
        _ = opProd B' j.1 * (1 - (A j.1).op) * opProd A' j.1 * opProd Binv j.1 := by
            rw [hBBinv_prod, mul_one, h1B_cancel]
        _ = (1 - (A j.1).op) * (opProd B' j.1 * opProd A' j.1) * opProd Binv j.1 := by
            rw [← hcomm_1A_B]; simp only [mul_assoc]
        _ = (1 - (A j.1).op) * opProd A' j.1 * (opProd B' j.1 * opProd Binv j.1) := by
            rw [hcomm_A_B]; simp only [mul_assoc]
        _ = (1 - (A j.1).op) * opProd A' j.1 := by rw [hBBinv_prod, mul_one]
        _ = opProd A' j.1 * (1 - (A j.1).op) := by
            refine (opProd_commute A' (1 - (A j.1).op) (fun l => ?_) j.1).symm
            rw [mul_sub, sub_mul, mul_one, one_mul]
            dsimp only [A']; split_ifs with hl
            · rw [hcomm l j.1]
            · simp
    have hA'_eq : opProd A' j.1 = opProd (fun l => (A l).op) j.1 :=
      opProd_congr _ _ fun l hl => by simp [A', Nat.lt_trans hl j.2]
    have hval : (opProd (fun l => B' l * B' l) j.1 * (1 - (B j).op * (B j).op)) (g j) =
        ((opProd (fun l => B' l * B' l) j.1 * (1 - (B j).op * (B j).op)) *
          (opProd Binv j.1 * c1B j * opProd (fun l => A' l * Binv l) j.1)) f := rfl
    rw [hval, hfull, hA'_eq, mul_sub, mul_one]
    rfl
  -- Bound ‖v_j‖^2 ≤ (16 / δ^2) * (‖u_j‖^2 - ‖u_{j+1}‖^2)
  have hv_norm_le : ∀ j : Fin N,
      ‖v j‖ ^ 2 ≤ (16 / δ ^ 2) * (‖u j.1‖ ^ 2 - ‖u (j.1 + 1)‖ ^ 2) := fun j => by
    have hv_sq : ‖v j‖ ^ 2 = RCLike.re ⟪((1 - (A j.1).op) * c1B j) (u j.1), u j.1⟫_ℂ := by
      have hinner : ⟪v j, v j⟫_ℂ = ⟪ContinuousLinearMap.adjoint D.J (v j), g j⟫_ℂ := by
        calc ⟪v j, v j⟫_ℂ = ⟪v j, (D.E j.castSucc - D.E j.succ) (D.J (g j))⟫_ℂ := rfl
          _ = ⟪(ContinuousLinearMap.adjoint (D.E j.castSucc - D.E j.succ)) (v j), D.J (g j)⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪v j, D.J (g j)⟫_ℂ := by
              have hadj : ContinuousLinearMap.adjoint (D.E j.castSucc - D.E j.succ) =
                  D.E j.castSucc - D.E j.succ := by
                rw [map_sub]
                exact congrArg₂ (· - ·) (D.E_selfAdjoint _) (D.E_selfAdjoint _)
              rw [hadj, hv_proj j]
          _ = ⟪ContinuousLinearMap.adjoint D.J (v j), g j⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left]
      have hstep : ContinuousLinearMap.adjoint D.J (v j) =
          (opProd (fun l => B' l * B' l) j.1 * (1 - (B j).op * (B j).op)) (g j) := by
        have := congrArg (fun T => T (g j)) (hJEJ_diff j)
        simpa [v] using this
      have hprod_B2 : opProd (fun l => B' l * B' l) j.1 = opProd B' j.1 * opProd B' j.1 :=
        opProd_mul B' B' hBB_comm j.1
      have hBBinv_prod : opProd B' j.1 * opProd Binv j.1 = 1 := by
        rw [← opProd_mul B' Binv hBBinv_comm j.1]
        have h1 : opProd (fun l => B' l * Binv l) j.1 = opProd (fun _ => 1) j.1 :=
          opProd_congr _ _ fun l _ => hB_Binv l
        rw [h1]; clear h1
        induction j.1 with | zero => rfl | succ k ih => simp [opProd, ih]
      have h1B_cancel : (1 - (B j).op * (B j).op) * c1B j = 1 - (A j.1).op := by
        rw [h1mB2 j]; dsimp only [c1B]
        rw [mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, ← hu1B j, Units.mul_inv]
        have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
        rw [mul_inv_cancel₀ hε_ne, one_smul, mul_one]
      have hcomm_Binv_1B : (1 - (B j).op * (B j).op) * opProd Binv j.1 =
          opProd Binv j.1 * (1 - (B j).op * (B j).op) := by
        refine (opProd_commute Binv (1 - (B j).op * (B j).op) (fun l => ?_) j.1).symm
        rw [mul_sub, sub_mul, mul_one, one_mul]
        have hl : Binv l * (B j).op = (B j).op * Binv l := by
          have := hBBinv_comm j.1 l; simpa [B', j.2] using this.symm
        rw [← mul_assoc, hl, mul_assoc, hl, ← mul_assoc]
      have hBinv_adj : ContinuousLinearMap.adjoint (opProd Binv j.1) = opProd Binv j.1 :=
        opProd_isSelfAdjoint Binv hBinv_sa hBinvBinv_comm j.1
      have hc1B_adj : ContinuousLinearMap.adjoint (c1B j) = c1B j := by
        dsimp only [c1B]
        change star (((ε : ℝ)⁻¹ : ℂ) • (↑(u1B j)⁻¹ : L2Space X ν →L[ℂ] L2Space X ν)) = _
        rw [star_smul, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
        have hsa1B : IsSelfAdjoint (u1B j : L2Space X ν →L[ℂ] L2Space X ν) := by
          rw [hu1B j]
          change ContinuousLinearMap.adjoint ((1 : L2Space X ν →L[ℂ] L2Space X ν) + (B j).op) = _
          rw [map_add]
          have h1adj : ContinuousLinearMap.adjoint (1 : L2Space X ν →L[ℂ] L2Space X ν) = 1 :=
            ContinuousLinearMap.adjoint_id
          rw [h1adj]
          exact congrArg (1 + ·) (hB_sa j)
        rw [(isSelfAdjoint_unit_inv (u1B j) hsa1B).star_eq]
      have hmid : (opProd Binv j.1 * (opProd (fun l => B' l * B' l) j.1 *
          (1 - (B j).op * (B j).op)) * opProd Binv j.1) * c1B j = 1 - (A j.1).op := by
        have hBinv_B_prod : opProd Binv j.1 * opProd B' j.1 = 1 := by
          rw [← opProd_mul Binv B' (fun a b => (hBBinv_comm b a).symm) j.1]
          have h1 : opProd (fun l => Binv l * B' l) j.1 = opProd (fun _ => 1) j.1 :=
            opProd_congr _ _ fun l _ => by
              rw [← hBBinv_comm l l]; exact hB_Binv l
          rw [h1]; clear h1
          induction j.1 with | zero => rfl | succ k ih => simp [opProd, ih]
        calc (opProd Binv j.1 * (opProd (fun l => B' l * B' l) j.1 *
              (1 - (B j).op * (B j).op)) * opProd Binv j.1) * c1B j
            = (opProd Binv j.1 * opProd B' j.1) * opProd B' j.1 *
              ((1 - (B j).op * (B j).op) * opProd Binv j.1) * c1B j := by
              rw [hprod_B2]; simp only [mul_assoc]
          _ = (opProd B' j.1 * opProd Binv j.1) * ((1 - (B j).op * (B j).op) * c1B j) := by
              rw [hBinv_B_prod, one_mul, hcomm_Binv_1B]; simp only [mul_assoc]
          _ = 1 - (A j.1).op := by rw [hBBinv_prod, one_mul, h1B_cancel]
      have hcomm_c1B : c1B j * (1 - (A j.1).op) = (1 - (A j.1).op) * c1B j := by
        dsimp only [c1B]
        rw [smul_mul_assoc, mul_smul_comm]
        congr 1
        refine unit_inv_commute (u1B j) (1 - (A j.1).op) ?_
        rw [hu1B j, add_mul, mul_add, one_mul, mul_one]
        congr 1
        rw [hB_op j, mul_sub, sub_mul, mul_one, one_mul]
        congr 1
        exact lazyStep_commute rfl ε
      have hinner2 : ⟪v j, v j⟫_ℂ = ⟪((1 - (A j.1).op) * c1B j) (u j.1), u j.1⟫_ℂ := by
        rw [hinner, hstep]
        dsimp only [g]
        rw [← ContinuousLinearMap.adjoint_inner_left (opProd Binv j.1), hBinv_adj]
        change ⟪((opProd Binv j.1 * (opProd (fun l => B' l * B' l) j.1 *
          (1 - (B j).op * (B j).op)) * opProd Binv j.1) * c1B j) (u j.1), c1B j (u j.1)⟫_ℂ = _
        rw [hmid, ← ContinuousLinearMap.adjoint_inner_left (c1B j), hc1B_adj]
        change ⟪(c1B j * (1 - (A j.1).op)) (u j.1), u j.1⟫_ℂ = _
        rw [hcomm_c1B]
      have hre := congrArg RCLike.re hinner2
      simpa only [inner_self_eq_norm_sq] using hre
    rw [hv_sq]
    have hstep_bound := reversible_operator_step_bound (A j.1).op_norm_le hδ0 hδ1 (hspec j.1)
      (uB j) (huB j) (u1B j) (hu1B j) (u j.1)
    have hu_succ : u (j.1 + 1) = ((A j.1).op * (↑(uB j)⁻¹)) (u j.1) := by
      dsimp only [u, opProd]
      have hcomm_j : opProd (fun l => A' l * Binv l) j.1 * (A' j.1 * Binv j.1) =
          (A' j.1 * Binv j.1) * opProd (fun l => A' l * Binv l) j.1 := by
        refine opProd_commute (fun l => A' l * Binv l) (A' j.1 * Binv j.1) (fun l => ?_) j.1
        have hAA : A' l * A' j.1 = A' j.1 * A' l := by
          dsimp only [A']; split_ifs with hl hj
          · exact hcomm l j.1
          · simp
          · simp
          · simp
        calc A' l * Binv l * (A' j.1 * Binv j.1)
            = A' l * (Binv l * A' j.1) * Binv j.1 := by simp only [mul_assoc]
          _ = A' l * (A' j.1 * Binv l) * Binv j.1 := by rw [← hABinv_comm j.1 l]
          _ = (A' l * A' j.1) * (Binv l * Binv j.1) := by simp only [mul_assoc]
          _ = (A' j.1 * A' l) * (Binv j.1 * Binv l) := by rw [hAA, hBinvBinv_comm l j.1]
          _ = A' j.1 * (A' l * Binv j.1) * Binv l := by simp only [mul_assoc]
          _ = A' j.1 * (Binv j.1 * A' l) * Binv l := by rw [hABinv_comm l j.1]
          _ = A' j.1 * Binv j.1 * (A' l * Binv l) := by simp only [mul_assoc]
      rw [hcomm_j]
      simp [A', Binv, j.2]
    rw [hu_succ]
    exact hstep_bound
  refine ⟨B, D, Z, ?_, ?_⟩
  · -- Norm bound ‖Z‖ ≤ (4 / δ) * ‖f‖
    have hZ_sq : ‖Z‖ ^ 2 ≤ ((4 / δ) * ‖f‖) ^ 2 := by
      have htele : ∑ j : Fin N, (‖u j.1‖ ^ 2 - ‖u (j.1 + 1)‖ ^ 2) = ‖u 0‖ ^ 2 - ‖u N‖ ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ‖u k‖ ^ 2 - ‖u (k + 1)‖ ^ 2) N]
        exact sum_range_sub_succ (fun k => ‖u k‖ ^ 2) N
      calc ‖Z‖ ^ 2 = ∑ j : Fin N, ‖v j‖ ^ 2 := hortho.1
        _ ≤ ∑ j : Fin N, (16 / δ ^ 2) * (‖u j.1‖ ^ 2 - ‖u (j.1 + 1)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hv_norm_le j
        _ = (16 / δ ^ 2) * ∑ j : Fin N, (‖u j.1‖ ^ 2 - ‖u (j.1 + 1)‖ ^ 2) := by
            rw [← Finset.mul_sum]
        _ = (16 / δ ^ 2) * (‖f‖ ^ 2 - ‖u N‖ ^ 2) := by
            rw [htele]; simp [u, opProd]
        _ ≤ (16 / δ ^ 2) * ‖f‖ ^ 2 := by
            have : 0 ≤ 16 / δ ^ 2 := by positivity
            nlinarith [sq_nonneg ‖u N‖]
        _ = ((4 / δ) * ‖f‖) ^ 2 := by ring
    nlinarith [norm_nonneg Z, show 0 ≤ (4 / δ) * ‖f‖ by positivity]
  · -- Representation P_n f = f - J^* Z + J^* (E_n Z)
    intro n
    have hZ_sub : ContinuousLinearMap.adjoint D.J (Z - D.E n Z) =
        f - opProd (fun l => (A l).op) n.1 f := by
      rw [hortho.2 n, map_sum]
      calc ∑ j : Fin N with j.1 < n.1, ContinuousLinearMap.adjoint D.J (v j)
          = ∑ j : Fin N with j.1 < n.1,
              (opProd (fun l => (A l).op) j.1 f - opProd (fun l => (A l).op) (j.1 + 1) f) :=
            Finset.sum_congr rfl fun j _ => hJstar_v j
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

/-- **Theorem (`CT:Theorem 1` = `CT:thm:reversible`, maximal and `r`-variation bounds):**
For commuting self-adjoint Markov operators `A_j` preserving `ν` with spectra in `[-1 + δ, 1]`
(`0 < δ ≤ 1`), `P_n = A_0 ⋯ A_{n-1}`, and every `f ∈ L^2(ν)`:
1. `‖sup_{n ≥ 0} |P_n f|‖_2 ≤ (1 + 12 / δ) ‖f‖_2`
2. For all `r > 2`, `‖V^r(P_n f : n ≥ 0)‖_2 ≤ (4 * M.C_lep / δ) * √(r / (r - 2)) * ‖f‖_2`
3. `P_n f` converges almost everywhere and in `L^2(ν)`. -/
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
  have h := max_var_conv_of_finite_representation M
    (fun n => opProd (fun j => (A j).op) n f) f (K := 4 / δ) (by positivity)
    (fun N => reversible_finite_representation R A hδ0 hδ1 hcomm hspec N f)
  have h1 : 1 + 3 * (4 / δ) = 1 + 12 / δ := by ring
  have h2 : (4 / δ) * M.C_lep = 4 * M.C_lep / δ := by ring
  simpa only [h1, h2] using h

end

end JumpsMultipleErgodic.MarkovReversible
