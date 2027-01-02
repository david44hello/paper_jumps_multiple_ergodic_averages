-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Common
public import JumpsMultipleErgodic.Defs.Markov
public import JumpsMultipleErgodic.Defs.BoxNorm

@[expose] public section

/-!
# Compiled non-vacuous witnesses for core definitions (`JumpsMultipleErgodic`)

Verifies that every core structure and hypothesis bundle admits a concrete, non-degenerate,
non-vacuous realization on `(Bool, boolUnif)`, ensuring no definition or hypothesis is vacuous.
-/

namespace JumpsMultipleErgodic.Witnesses

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-- Uniform probability measure on `Bool`: mass `1/2` on `false` and `1/2` on `true`. -/
def boolUnif : Measure Bool :=
  ((1 : ℝ≥0∞) / 2) • Measure.dirac false + ((1 : ℝ≥0∞) / 2) • Measure.dirac true

instance : IsProbabilityMeasure boolUnif where
  measure_univ := by
    simp only [boolUnif, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- The bit-flip automorphism `Bool ≃ᵐ Bool`. -/
def boolFlip : Bool ≃ᵐ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

lemma boolFlip_measurePreserving : MeasurePreserving boolFlip boolUnif boolUnif := by
  constructor
  · exact boolFlip.measurable
  · ext s _
    rw [Measure.map_apply boolFlip.measurable (MeasurableSet.of_discrete)]
    simp only [boolUnif, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete), boolFlip, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    by_cases h1 : false ∈ s <;> by_cases h2 : true ∈ s <;>
      simp [h1, h2, add_comm]

/-- Concrete non-vacuous witness for `CommutingAutomorphisms` with `k = 2` on `(Bool, boolUnif)`:
`T_0 = id`, `T_1 = boolFlip` (distinct maps, nontrivial action). -/
theorem witnessCommutingAutos :
    CommutingAutomorphisms boolUnif
      (fun i : Fin 2 => if i.1 = 0 then MeasurableEquiv.refl Bool else boolFlip) where
  measurePreserving i := by
    fin_cases i
    · exact MeasurePreserving.id boolUnif
    · exact boolFlip_measurePreserving
  commute i j x := by
    fin_cases i <;> fin_cases j <;> simp

/-- Concrete non-vacuous witness for `CommutingMeasurePreserving` with `k = 2`. -/
theorem witnessCommutingMP :
    CommutingMeasurePreserving boolUnif
      (fun i : Fin 2 => if i.1 = 0 then (id : Bool → Bool) else (boolFlip : Bool → Bool)) where
  measurePreserving i := by
    fin_cases i
    · exact MeasurePreserving.id boolUnif
    · exact boolFlip_measurePreserving
  commute i j := by
    fin_cases i <;> fin_cases j <;> ext b <;> simp

/-- The identity Markov operator on `(Bool, boolUnif)` is a non-vacuous `MarkovOp`. -/
def witnessIdMarkovOp : Markov.MarkovOp boolUnif where
  kernel := Kernel.id
  isMarkov := inferInstance
  preserves := by
    ext s hs
    rw [Measure.bind_apply hs Kernel.id.aemeasurable]
    simp [Kernel.id_apply, lintegral_indicator_one hs]
  op := 1
  op_norm_le := ContinuousLinearMap.norm_id_le
  op_ae_eq f := by
    filter_upwards with x
    simp [Kernel.id_apply]

/-- Non-degeneracy: `L2Space Bool boolUnif` is nontrivial (the constant `1` vector has norm `1`). -/
theorem witness_L2_nontrivial :
    ∃ f : Markov.L2Space Bool boolUnif, ‖f‖ = 1 := by
  refine ⟨Lp.const 2 boolUnif (1 : ℂ), ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_const 2 boolUnif (1 : ℂ))]
  change (eLpNorm (fun _ : Bool => (1 : ℂ)) 2 boolUnif).toReal = 1
  rw [eLpNorm_const (1 : ℂ) (by norm_num) (NeZero.ne boolUnif)]
  have hu : ({false, true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  simp only [enorm_one, one_mul, ENNReal.toReal_ofNat]
  rw [show boolUnif Set.univ = 1 from measure_univ]
  norm_num

/-- Non-degeneracy of `multipleErgodicAvg`: on constant `1` functions, `A_N(x) = 1` for `N ≥ 1`. -/
theorem witness_avg_const_one {k : ℕ} (S : Fin k → Bool → Bool) {N : ℕ} (hN : 1 ≤ N) (x : Bool) :
    multipleErgodicAvg S (fun _ _ => (1 : ℂ)) N x = 1 := by
  unfold multipleErgodicAvg
  have h0 : N ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  simp only [Finset.prod_const_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0)

/-- Non-degeneracy of `gammaBox`: on constant `1` function at `L = 1`, `gammaBoxPow = 1`. -/
theorem witness_gammaBoxPow_const_one {k : ℕ} (Ds : Fin k → Bool ≃ᵐ Bool) :
    BoxNorm.gammaBoxPow boolUnif Ds 1 (fun _ => (1 : ℂ)) = 1 := by
  unfold BoxNorm.gammaBoxPow BoxNorm.intCube BoxNorm.triWeight
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, one_pow, inv_one, one_mul]
  have hIoo : Finset.Ioo (-(1 : ℤ)) (1 : ℤ) = {0} := by decide
  simp only [hIoo, Fintype.piFinset_singleton, Finset.sum_singleton]
  have hiter : ∀ (m : ℕ) (D : Fin m → Bool ≃ᵐ Bool) (h : Fin m → ℤ) (x : Bool),
      BoxNorm.iteratedMulDiff D h (fun _ => (1 : ℂ)) x = 1 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro D h x
      simp only [BoxNorm.iteratedMulDiff, BoxNorm.mulDiff, ih, star_one, mul_one]
  simp only [hiter, integral_const, mul_one, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul, RCLike.re_to_complex, Complex.one_re, Int.cast_zero, abs_zero,
    zero_div, sub_zero, max_eq_right zero_le_one, Finset.prod_const_one]

end

end JumpsMultipleErgodic.Witnesses
