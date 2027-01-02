-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Markov
public import JumpsMultipleErgodic.Defs.BoxNorm
public import JumpsMultipleErgodic.Defs.Digits
public import JumpsMultipleErgodic.Proofs.MarkovReversible
public import JumpsMultipleErgodic.Proofs.MarkovJumps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Sections 11.5–11.6 (`CT:Theorem 4` & `CT:Theorem 5` & `CT:Theorem 7` digit parts)

Proves:
- `dirichletMean_bounds`: Dirichlet mean bounds `-(1/2) ≤ dirichletMean b t ≤ 1` (`L7081-L7087`)
- `exists_digitStep_markovOp`: realization of each symmetric digit average `digitAvgFun` as a
  self-adjoint `MarkovOp ν` with spectrum in `[-1/2, 1]`
- `ct_theorem_4_core`: uniform `r`-variation, jump, and a.e./`L^2` convergence bounds for
  tail products `H_{m,n} f` and `H_{m,∞} f` (`CT:Theorem 4`)
- `ct_theorem_5_recurrence`: backward telescoping recurrence for `F_{m,n}` (`CT:Theorem 5`).
-/

namespace JumpsMultipleErgodic.MarkovDigits

open MeasureTheory ProbabilityTheory Finset Filter Topology
  JumpsMultipleErgodic.Markov JumpsMultipleErgodic.BoxNorm
  JumpsMultipleErgodic.MarkovReversible JumpsMultipleErgodic.MarkovJumps
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

universe u

/-- Elementary Dirichlet kernel bound (`L7081-L7087`):
for every `b : ℕ` and `t : ℝ`, `-(1 / 2) ≤ dirichletMean b t ≤ 1`. -/
theorem dirichletMean_bounds (b : ℕ) (t : ℝ) :
    -(1 / 2 : ℝ) ≤ dirichletMean b t ∧ dirichletMean b t ≤ 1 := by
  have hden_pos : (0 : ℝ) < (2 * b + 1 : ℝ) := by positivity
  have hcard : (Finset.Icc (-(b : ℤ)) (b : ℤ)).card = 2 * b + 1 := by
    rw [Int.card_Icc]
    omega
  have hupper : dirichletMean b t ≤ 1 := by
    unfold dirichletMean
    have hsum : ∑ a ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), Real.cos ((a : ℝ) * t) ≤
        ∑ _a ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), (1 : ℝ) :=
      Finset.sum_le_sum fun a _ => Real.cos_le_one _
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hsum
    calc ((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), Real.cos ((a : ℝ) * t)
        ≤ ((2 * b + 1 : ℝ))⁻¹ * (2 * b + 1 : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hden_pos.ne'
  refine ⟨?_, hupper⟩
  -- Reduce t modulo 2π and by evenness to t ∈ [0, π]
  have hper : ∀ x : ℝ, dirichletMean b (x + 2 * Real.pi) = dirichletMean b x := fun x => by
    unfold dirichletMean
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_add, show (a : ℝ) * (2 * Real.pi) = (a : ℝ) * (2 * Real.pi) from rfl]
    exact Real.cos_add_int_mul_two_pi ((a : ℝ) * x) a
  have heven : ∀ x : ℝ, dirichletMean b (-x) = dirichletMean b x := fun x => by
    unfold dirichletMean
    congr 1
    refine Finset.sum_congr rfl fun a _ => by rw [mul_neg, Real.cos_neg]
  -- Reduce any t to s ∈ [0, π] with dirichletMean b t = dirichletMean b s
  suffices hmain : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi → -(1 / 2 : ℝ) ≤ dirichletMean b s by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    let r : ℝ := t - k * (2 * Real.pi)
    have hr0 : 0 ≤ r := by
      dsimp only [r, k]
      have := Int.floor_le (t / (2 * Real.pi))
      have := (le_div_iff₀ h2pi).mp this
      linarith
    have hr1 : r < 2 * Real.pi := by
      dsimp only [r, k]
      have := Int.lt_floor_add_one (t / (2 * Real.pi))
      have := (div_lt_iff₀ h2pi).mp this
      linarith
    have hteq : dirichletMean b t = dirichletMean b r := by
      have ht : t = r + k * (2 * Real.pi) := by dsimp only [r]; ring
      rw [ht]
      unfold dirichletMean
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_add]
      have : (a : ℝ) * ((k : ℝ) * (2 * Real.pi)) = ((a * k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this]
      exact Real.cos_add_int_mul_two_pi ((a : ℝ) * r) (a * k)
    rw [hteq]
    by_cases hle : r ≤ Real.pi
    · exact hmain r hr0 hle
    · have hs0 : 0 ≤ 2 * Real.pi - r := by linarith
      have hs1 : 2 * Real.pi - r ≤ Real.pi := by linarith
      have hsym : dirichletMean b r = dirichletMean b (2 * Real.pi - r) := by
        rw [← heven (2 * Real.pi - r), neg_sub]
        have : r = (r - 2 * Real.pi) + 2 * Real.pi := by ring
        conv_lhs => rw [this]
        exact hper (r - 2 * Real.pi)
      rw [hsym]
      exact hmain (2 * Real.pi - r) hs0 hs1
  intro s hs0 hs1
  by_cases hs_zero : s = 0
  · subst hs_zero
    unfold dirichletMean
    simp [hcard, hden_pos.ne']
    norm_num
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
  have hhalf_pos : 0 < s / 2 := by linarith
  have hhalf_le : s / 2 ≤ Real.pi / 2 := by linarith
  have hsin_pos : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
  -- Dirichlet telescoping identity: 2 sin(s/2) ∑_{a=-b}^b cos(a s) = 2 sin((2b+1)s/2)
  have htele : 2 * Real.sin (s / 2) * ∑ a ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), Real.cos ((a : ℝ) * s) =
      2 * Real.sin (((2 * b + 1 : ℝ) * s) / 2) := by
    have hstep : ∀ n : ℕ,
        2 * Real.sin (s / 2) * ∑ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.cos ((a : ℝ) * s) =
        2 * Real.sin (((2 * n + 1 : ℝ) * s) / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
        rw [mul_add, mul_add, ih]
        push_cast
        have hcos_neg : Real.cos (-(↑n + 1) * s) = Real.cos ((↑n + 1) * s) := by
          rw [neg_mul, Real.cos_neg]
        rw [hcos_neg]
        have htrig : 2 * Real.sin (s / 2) * Real.cos ((↑n + 1) * s) =
            Real.sin (((2 * (↑n + 1) + 1) * s) / 2) - Real.sin (((2 * ↑n + 1) * s) / 2) := by
          have h1 : (((2 * (↑n + 1) + 1) * s) / 2 : ℝ) = (↑n + 1) * s + s / 2 := by ring
          have h2 : (((2 * ↑n + 1) * s) / 2 : ℝ) = (↑n + 1) * s - s / 2 := by ring
          rw [h1, h2, Real.sin_add, Real.sin_sub]
          ring
        linarith
    exact hstep b
  have hval : dirichletMean b s =
      Real.sin (((2 * b + 1 : ℝ) * s) / 2) / ((2 * b + 1 : ℝ) * Real.sin (s / 2)) := by
    unfold dirichletMean
    have hmul := htele
    have hsin_ne : Real.sin (s / 2) ≠ 0 := hsin_pos.ne'
    field_simp at hmul ⊢
    linarith
  rw [hval]
  by_cases hangle : ((2 * b + 1 : ℝ) * s) / 2 ≤ Real.pi
  · have hsin_nn : 0 ≤ Real.sin (((2 * b + 1 : ℝ) * s) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hangle
    have hpos_div : 0 ≤ Real.sin (((2 * b + 1 : ℝ) * s) / 2) / ((2 * b + 1 : ℝ) * Real.sin (s / 2)) :=
      div_nonneg hsin_nn (by positivity)
    linarith
  · push_neg at hangle
    have hjordan : (2 / Real.pi) * (s / 2) ≤ Real.sin (s / 2) :=
      Real.mul_le_sin hhalf_pos.le hhalf_le
    have hden_gt : (2 : ℝ) < (2 * b + 1 : ℝ) * Real.sin (s / 2) := by
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp
        _ < (2 / Real.pi) * (((2 * b + 1 : ℝ) * s) / 2) := by gcongr
        _ = (2 * b + 1 : ℝ) * ((2 / Real.pi) * (s / 2)) := by ring
        _ ≤ (2 * b + 1 : ℝ) * Real.sin (s / 2) := by gcongr
    have hsin_ge : (-1 : ℝ) ≤ Real.sin (((2 * b + 1 : ℝ) * s) / 2) := Real.neg_one_le_sin _
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma foldl_trans_init {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    ∀ (n : ℕ) (e : X ≃ᵐ X),
      (List.replicate n T).foldl MeasurableEquiv.trans e =
        e.trans ((List.replicate n T).foldl MeasurableEquiv.trans (MeasurableEquiv.refl X))
  | 0, e => by ext x; rfl
  | n + 1, e => by
      simp only [List.replicate_succ, List.foldl_cons]
      rw [foldl_trans_init T n (e.trans T), foldl_trans_init T n ((MeasurableEquiv.refl X).trans T)]
      ext x
      rfl

private lemma autoPow_zero {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) :
    autoPow S 0 = MeasurableEquiv.refl X := rfl

private lemma autoPow_nat_succ {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ) :
    autoPow S ((n + 1 : ℕ) : ℤ) = S.trans (autoPow S (n : ℤ)) := by
  change (List.replicate (n + 1) S).foldl MeasurableEquiv.trans (MeasurableEquiv.refl X) =
    S.trans ((List.replicate n S).foldl MeasurableEquiv.trans (MeasurableEquiv.refl X))
  simp only [List.replicate_succ, List.foldl_cons]
  rw [foldl_trans_init S n ((MeasurableEquiv.refl X).trans S)]
  ext x
  rfl

private lemma autoPow_nat_succ_right {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ) :
    autoPow S ((n + 1 : ℕ) : ℤ) = (autoPow S (n : ℤ)).trans S := by
  induction n with
  | zero =>
    ext x
    simp [autoPow]
  | succ n ih =>
    conv_lhs => rw [autoPow_nat_succ, ih]
    conv_rhs => rw [autoPow_nat_succ]
    ext x
    rfl

private lemma autoPow_negSucc_eq {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ) :
    autoPow S (Int.negSucc n) = autoPow S.symm ((n + 1 : ℕ) : ℤ) := rfl

private lemma autoPow_symm_nat {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ) :
    (autoPow S (n : ℤ)).symm = autoPow S.symm (n : ℤ) := by
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
    rw [autoPow_nat_succ, autoPow_nat_succ_right, ← ih]
    ext x; rfl

private lemma autoPow_neg {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (m : ℤ) :
    autoPow S (-m) = (autoPow S m).symm := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => ext x; rfl
    | succ n =>
      change autoPow S (Int.negSucc n) = (autoPow S ((n + 1 : ℕ) : ℤ)).symm
      rw [autoPow_negSucc_eq, autoPow_symm_nat]
  | negSucc n =>
    change autoPow S ((n + 1 : ℕ) : ℤ) = (autoPow S (Int.negSucc n)).symm
    rw [autoPow_negSucc_eq, autoPow_symm_nat, MeasurableEquiv.symm_symm]

private lemma autoPow_add_one {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (m : ℤ) :
    autoPow S (m + 1) = (autoPow S m).trans S := by
  cases m with
  | ofNat n =>
    exact autoPow_nat_succ_right S n
  | negSucc n =>
    cases n with
    | zero =>
      change MeasurableEquiv.refl X = (autoPow S.symm (1 : ℤ)).trans S
      ext x
      simp [autoPow]
    | succ n =>
      have h1 : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [h1, autoPow_negSucc_eq, autoPow_negSucc_eq]
      rw [autoPow_nat_succ_right S.symm (n + 1)]
      ext x
      simp

private lemma autoPow_sub_one {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (m : ℤ) :
    autoPow S (m - 1) = (autoPow S m).trans S.symm := by
  have h := autoPow_add_one S (m - 1)
  rw [sub_add_cancel] at h
  ext x
  have hx := congrArg (fun e : X ≃ᵐ X => S.symm (e x)) h
  simpa using hx.symm

private lemma autoPow_add {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (m n : ℤ) :
    autoPow S (m + n) = (autoPow S m).trans (autoPow S n) := by
  induction n using Int.induction_on with
  | zero => ext x; simp [autoPow_zero]
  | succ k ih =>
    rw [← add_assoc, autoPow_add_one, ih, autoPow_add_one]
    ext x; rfl
  | pred k ih =>
    rw [← add_sub_assoc, autoPow_sub_one, ih, autoPow_sub_one]
    ext x; rfl

private lemma measurePreserving_symm {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S ν ν) :
    MeasurePreserving S.symm ν ν := by
  refine ⟨S.symm.measurable, ?_⟩
  conv_lhs => rw [← hS.map_eq]
  rw [Measure.map_map S.symm.measurable S.measurable]
  have hid : (S.symm : X → X) ∘ (S : X → X) = id := funext fun x => S.symm_apply_apply x
  rw [hid]
  exact Measure.map_id

private lemma autoPow_mp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S ν ν) (m : ℤ) :
    MeasurePreserving (autoPow S m) ν ν := by
  have hS_symm := measurePreserving_symm S hS
  induction m using Int.induction_on with
  | zero => exact MeasurePreserving.id ν
  | succ k ih =>
    rw [autoPow_add_one]
    exact hS.comp ih
  | pred k ih =>
    rw [autoPow_sub_one]
    exact hS_symm.comp ih

private lemma geom_sum_root_unity (M : ℕ) (hM : 0 < M) (m : ℤ)
    (hm_lt : m.natAbs < M) :
    ∑ k : Fin M, Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (m : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
      if m = 0 then (M : ℂ) else 0 := by
  split_ifs with hm0
  · subst hm0
    simp
  · let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ))
    have hterm : ∀ k : Fin M,
        Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (m : ℝ) / (M : ℝ) : ℝ) : ℂ)) = ζ ^ k.1 := by
      intro k
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
    have hζ_ne : ζ ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hmul : ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) = ((n : ℝ) * (2 * Real.pi) : ℝ) := by
        have h1 : Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) =
            Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          rw [hn]; push_cast; ring
        exact mul_left_cancel₀ hI h1
      have hreal : 2 * Real.pi * (m : ℝ) / (M : ℝ) = (n : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective hmul
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      have hm_eq : (m : ℝ) = (n : ℝ) * (M : ℝ) := by
        have h1 : (m : ℝ) / (M : ℝ) = (n : ℝ) := by
          have : 2 * Real.pi * ((m : ℝ) / (M : ℝ)) = 2 * Real.pi * (n : ℝ) := by
            rw [← mul_div_assoc]; linarith
          exact mul_left_cancel₀ hpi this
        exact (div_eq_iff hM_ne).mp h1
      have hm_int : m = n * (M : ℤ) := by
        exact_mod_cast hm_eq
      have hdiv : M ∣ m.natAbs := by
        refine ⟨n.natAbs, ?_⟩
        rw [hm_int, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
      exact not_le_of_gt hm_lt (Nat.le_of_dvd hpos hdiv)
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have harg : (M : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma spectrum_subset_Icc_of_selfAdjoint_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) {a : ℝ}
    (hlow : ∀ f : H, a * ‖f‖ ^ 2 ≤ RCLike.re ⟪T f, f⟫_ℂ) :
    spectrum ℝ T ⊆ Set.Icc a 1 := by
  intro t ht
  rw [Set.mem_Icc]
  constructor
  · by_contra hlt
    push_neg at hlt
    set c : ℝ := a - t
    have hc : 0 < c := sub_pos.mpr hlt
    let S : H →L[ℂ] H := T - (t : ℂ) • (1 : H →L[ℂ] H)
    have hS_bound : ∀ f : H, c * ‖f‖ ≤ ‖S f‖ := by
      intro f
      have hinner : c * ‖f‖ ^ 2 ≤ RCLike.re ⟪S f, f⟫_ℂ := by
        have h1 : ⟪S f, f⟫_ℂ = ⟪T f, f⟫_ℂ - (t : ℂ) * ⟪f, f⟫_ℂ := by
          change ⟪T f - (t : ℂ) • f, f⟫_ℂ = ⟪T f, f⟫_ℂ - (t : ℂ) * ⟪f, f⟫_ℂ
          rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
        rw [h1, map_sub]
        have hre_self : RCLike.re ((t : ℂ) * ⟪f, f⟫_ℂ) = t * ‖f‖ ^ 2 := by
          change ((t : ℂ) * ⟪f, f⟫_ℂ).re = t * ‖f‖ ^ 2
          rw [Complex.re_ofReal_mul]
          congr 1
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
          rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
          exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
        rw [hre_self]
        have := hlow f
        dsimp only [c]; linarith
      by_cases hf : ‖f‖ = 0
      · rw [hf, mul_zero]; exact norm_nonneg _
      · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
        have hcs : RCLike.re ⟪S f, f⟫_ℂ ≤ ‖S f‖ * ‖f‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm (S f) f)
        have : c * ‖f‖ * ‖f‖ ≤ ‖S f‖ * ‖f‖ := by nlinarith
        exact le_of_mul_le_mul_right this hf_pos
    have hS_inj : Function.Injective S := by
      intro x y hxy
      have hsub : S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hle := hS_bound (x - y)
      rw [hsub, norm_zero] at hle
      have h0 : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hS_closed : IsClosed (LinearMap.range S.toLinearMap : Set H) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u y hu hy
      choose v hv using hu
      have hv' : ∀ k, S (v k) = u k := hv
      have hv_cauchy : CauchySeq v := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hu_cauchy := hy.cauchySeq
        rw [Metric.cauchySeq_iff] at hu_cauchy
        obtain ⟨N, hN⟩ := hu_cauchy (c * ε) (mul_pos hc hε)
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 := hS_bound (v m - v n)
        rw [map_sub, hv' m, hv' n] at h1
        have h2 : ‖u m - u n‖ < c * ε := by simpa [dist_eq_norm] using hN m hm n hn
        nlinarith
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv_cauchy
      have hSx : Tendsto (fun n => S (v n)) atTop (𝓝 (S x)) := (S.continuous.tendsto x).comp hx
      have hu_eq : (fun n => S (v n)) = u := funext hv'
      rw [hu_eq] at hSx
      exact ⟨x, tendsto_nhds_unique hSx hy⟩
    have hS_surj : Function.Surjective S := by
      have hbot : (LinearMap.range S.toLinearMap)ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        have hinner0 : ⟪S y, y⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ y).mp hy (S y) ⟨y, rfl⟩
        have h0 : c * ‖y‖ ^ 2 ≤ 0 := by
          have h1 : ⟪S y, y⟫_ℂ = ⟪T y, y⟫_ℂ - (t : ℂ) * ⟪y, y⟫_ℂ := by
            change ⟪T y - (t : ℂ) • y, y⟫_ℂ = ⟪T y, y⟫_ℂ - (t : ℂ) * ⟪y, y⟫_ℂ
            rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
          have hre_self : RCLike.re ((t : ℂ) * ⟪y, y⟫_ℂ) = t * ‖y‖ ^ 2 := by
            change ((t : ℂ) * ⟪y, y⟫_ℂ).re = t * ‖y‖ ^ 2
            rw [Complex.re_ofReal_mul]
            congr 1
            have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y
            rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
            exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
          have hre0 : RCLike.re ⟪S y, y⟫_ℂ = 0 := by rw [hinner0, map_zero]
          rw [h1, map_sub, hre_self] at hre0
          have := hlow y
          dsimp only [c]; linarith
        have hsq0 : ‖y‖ ^ 2 ≤ 0 := by nlinarith
        have hnorm0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
        exact norm_eq_zero.mp hnorm0
      haveI : CompleteSpace (LinearMap.range S.toLinearMap) := hS_closed.completeSpace_coe
      have htop : LinearMap.range S.toLinearMap = ⊤ := by
        rw [← (LinearMap.range S.toLinearMap).orthogonal_orthogonal, hbot]
        ext x; simp
      intro y
      have hy : y ∈ LinearMap.range S.toLinearMap := by rw [htop]; trivial
      exact hy
    have hker : LinearMap.ker S.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hS_inj
    have hrange : LinearMap.range S.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hS_surj
    let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective S hker hrange
    have hS_unit : IsUnit S := by
      rw [isUnit_iff_exists]
      refine ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
      · exact ContinuousLinearMap.ext fun x => show e (e.symm x) = x from e.apply_symm_apply x
      · exact ContinuousLinearMap.ext fun x => show e.symm (e x) = x from e.symm_apply_apply x
    have hneg : algebraMap ℝ (H →L[ℂ] H) t - T = -S := by
      ext x
      change (t : ℝ) • x - T x = -(T x - (t : ℂ) • x)
      rw [Complex.coe_smul]
      abel
    have hu : IsUnit (algebraMap ℝ (H →L[ℂ] H) t - T) := by
      rw [hneg]; exact hS_unit.neg
    exact ht hu
  · by_contra hgt
    push_neg at hgt
    have ht_pos : 0 < t := by linarith
    have hinv_norm : ‖((t⁻¹ : ℝ) : ℂ) • T‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      calc t⁻¹ * ‖T‖ ≤ t⁻¹ * 1 := by gcongr
        _ < 1 := by linarith
    have hu1 : IsUnit ((1 : H →L[ℂ] H) - ((t⁻¹ : ℝ) : ℂ) • T) :=
      isUnit_one_sub_of_norm_lt_one hinv_norm
    have htu : IsUnit ((t : ℂ) • (1 : H →L[ℂ] H)) := by
      refine ⟨Units.mk ((t : ℂ) • (1 : H →L[ℂ] H)) (((t⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ?_ ?_, rfl⟩
      · exact ContinuousLinearMap.ext fun x => by
          change (t : ℂ) • (((t⁻¹ : ℝ) : ℂ) • x) = x
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne', Complex.ofReal_one, one_smul]
      · exact ContinuousLinearMap.ext fun x => by
          change ((t⁻¹ : ℝ) : ℂ) • ((t : ℂ) • x) = x
          rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one, one_smul]
    have hprod : algebraMap ℝ (H →L[ℂ] H) t - T =
        ((t : ℂ) • (1 : H →L[ℂ] H)) * ((1 : H →L[ℂ] H) - ((t⁻¹ : ℝ) : ℂ) • T) := by
      ext x
      change (t : ℝ) • x - T x = (t : ℂ) • (x - ((t⁻¹ : ℝ) : ℂ) • T x)
      rw [← Complex.coe_smul, smul_sub, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ ht_pos.ne', Complex.ofReal_one, one_smul]
    exact ht (show IsUnit (algebraMap ℝ (H →L[ℂ] H) t - T) by rw [hprod]; exact htu.mul hu1)

private lemma clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (T : ι → E →L[ℂ] F) (x : E) :
    (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change T a x + (∑ i ∈ s, T i) x = T a x + ∑ i ∈ s, T i x
    rw [ih]

private lemma measure_finset_sum_apply' {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma lintegral_finset_sum_meas' {X ι : Type*} [MeasurableSpace X] (ν : Measure X)
    (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂ν = ∑ i ∈ s, ∫⁻ x, f i x ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integrable_finset_sum_measure' {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) {g : X → ℂ} (hg : ∀ i ∈ s, Integrable g (μ i)) :
    Integrable g (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) {g : X → ℂ} (hg : ∀ i ∈ s, Integrable g (μ i)) :
    ∫ y, g y ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ y, g y ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : Integrable g (μ a) := hg a (Finset.mem_insert_self a s)
    have h2 : Integrable g (∑ i ∈ s, μ i) :=
      integrable_finset_sum_measure' s μ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [integral_add_measure h1 h2, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

/-- Single-digit symmetric average is a self-adjoint `MarkovOp ν` with spectrum in `[-1/2, 1]`
(so `SpectrumInIcc` holds with `δ = 1/2`). -/
theorem exists_digitStep_markovOp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (S : X ≃ᵐ X) (hS : MeasurePreserving S ν ν) (d b : ℕ) :
    ∃ A : MarkovOp ν,
      SpectrumInIcc A.op (1 / 2) ∧
      ∀ f : L2Space X ν, (A.op f : X → ℂ) =ᵐ[ν] digitAvgFun S d b (f : X → ℂ) := by
  let I : Finset ℤ := Finset.Icc (-(b : ℤ)) (b : ℤ)
  have hI_card : I.card = 2 * b + 1 := by
    dsimp only [I]; rw [Int.card_Icc]; omega
  have hden_pos : (0 : ℝ) < (2 * b + 1 : ℝ) := by positivity
  -- Define the Markov kernel κ(x) = (2b+1)⁻¹ ∑_{a=-b}^b δ_{S^{a d} x}
  let κ : Kernel X X := {
    toFun := fun x =>
      ((2 * b + 1 : ℝ≥0∞))⁻¹ • ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x)
    measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
      have hsum : Measurable (fun x : X => ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x) s) :=
        Finset.measurable_sum I fun a _ =>
          ((Measure.measurable_coe hs).comp Measure.measurable_dirac).comp
            (autoPow S (a * (d : ℤ))).measurable
      have hmul := hsum.const_mul (((2 * b + 1 : ℝ≥0∞))⁻¹)
      have heq : (fun x : X => (((2 * b + 1 : ℝ≥0∞))⁻¹ • ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x)) s) =
          fun x => ((2 * b + 1 : ℝ≥0∞))⁻¹ * ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x) s := by
        ext x; simp [measure_finset_sum_apply']
      rw [heq]
      exact hmul
  }
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun x => ⟨?_⟩⟩
    change (((2 * b + 1 : ℝ≥0∞))⁻¹ • ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x)) Set.univ = 1
    simp only [Measure.smul_apply, smul_eq_mul, measure_finset_sum_apply',
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, hI_card, nsmul_eq_mul, mul_one]
    have hne0 : ((2 * b + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnetop : ((2 * b + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcast : ((2 * b + 1 : ℕ) : ℝ≥0∞) = (2 * (b : ℝ≥0∞) + 1) := by push_cast; rfl
    rw [← hcast]
    exact ENNReal.inv_mul_cancel hne0 hnetop
  have hκ_pres : ν.bind κ = ν := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    have hmeas_a : ∀ a ∈ I, Measurable (fun x : X => Measure.dirac (autoPow S (a * (d : ℤ)) x) s) :=
      fun a _ => ((Measure.measurable_coe hs).comp Measure.measurable_dirac).comp
        (autoPow S (a * (d : ℤ))).measurable
    have hrew : (fun x : X => κ x s) =
        fun x => ((2 * b + 1 : ℝ≥0∞))⁻¹ * ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x) s := by
      ext x; simp [κ, measure_finset_sum_apply']
    rw [hrew, lintegral_const_mul _ (Finset.measurable_sum I hmeas_a),
      lintegral_finset_sum_meas' ν I _ hmeas_a]
    have hterm : ∀ a ∈ I, ∫⁻ x, Measure.dirac (autoPow S (a * (d : ℤ)) x) s ∂ν = ν s := by
      intro a _
      have hmp := autoPow_mp S hS (a * (d : ℤ))
      have hind : (fun x : X => Measure.dirac (autoPow S (a * (d : ℤ)) x) s) =
          (autoPow S (a * (d : ℤ)) ⁻¹' s).indicator 1 := by
        ext x
        rw [Measure.dirac_apply' _ hs]
        by_cases hx : autoPow S (a * (d : ℤ)) x ∈ s <;> simp [hx]
      rw [hind, lintegral_indicator_one (hs.preimage (autoPow S (a * (d : ℤ))).measurable),
        hmp.measure_preimage hs.nullMeasurableSet]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hI_card, nsmul_eq_mul]
    have hne0 : ((2 * b + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnetop : ((2 * b + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcast : ((2 * b + 1 : ℕ) : ℝ≥0∞) = (2 * (b : ℝ≥0∞) + 1) := by push_cast; rfl
    rw [← mul_assoc, ← hcast, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
  -- Define Koopman unitaries U m : L2Space X ν →L[ℂ] L2Space X ν for m : ℤ
  let U : ℤ → (L2Space X ν →L[ℂ] L2Space X ν) := fun m =>
    (Lp.compMeasurePreservingₗᵢ ℂ (autoPow S (m * (d : ℤ))) (autoPow_mp S hS (m * (d : ℤ)))).toContinuousLinearMap
  have hU_norm : ∀ (m : ℤ) (f : L2Space X ν), ‖U m f‖ = ‖f‖ := fun m f =>
    Lp.norm_compMeasurePreserving f (autoPow_mp S hS (m * (d : ℤ)))
  have hU_op_norm : ∀ m : ℤ, ‖U m‖ ≤ 1 := fun m =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by rw [one_mul, hU_norm])
  have hU_ae : ∀ (m : ℤ) (f : L2Space X ν),
      (U m f : X → ℂ) =ᵐ[ν] fun x => (f : X → ℂ) (autoPow S (m * (d : ℤ)) x) := fun m f =>
    Lp.coeFn_compMeasurePreserving f (autoPow_mp S hS (m * (d : ℤ)))
  have hU_comp : ∀ (m n : ℤ) (f : L2Space X ν), U m (U n f) = U (m + n) f := by
    intro m n f
    apply Lp.ext_iff.mpr
    have h1 := hU_ae m (U n f)
    have h2 := (autoPow_mp S hS (m * (d : ℤ))).quasiMeasurePreserving.ae_eq_comp (hU_ae n f)
    have h3 := hU_ae (m + n) f
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3]
    congr 1
    have heq : (m + n) * (d : ℤ) = m * (d : ℤ) + n * (d : ℤ) := by ring
    rw [heq, autoPow_add]
    rfl
  have hU_zero : ∀ f : L2Space X ν, U 0 f = f := by
    intro f
    apply Lp.ext_iff.mpr
    filter_upwards [hU_ae 0 f] with x hx
    simpa [autoPow_zero] using hx
  have hU_inner : ∀ (m : ℤ) (f g : L2Space X ν), ⟪U m f, U m g⟫_ℂ = ⟪f, g⟫_ℂ := by
    intro m f g
    rw [L2.inner_def, L2.inner_def]
    have hmp := autoPow_mp S hS (m * (d : ℤ))
    have hae : (fun x => ⟪(U m f : X → ℂ) x, (U m g : X → ℂ) x⟫_ℂ) =ᵐ[ν]
        (fun x => ⟪(f : X → ℂ) (autoPow S (m * (d : ℤ)) x), (g : X → ℂ) (autoPow S (m * (d : ℤ)) x)⟫_ℂ) := by
      filter_upwards [hU_ae m f, hU_ae m g] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hae]
    exact hmp.integral_comp' (fun y => ⟪(f : X → ℂ) y, (g : X → ℂ) y⟫_ℂ)
  have hU_adj : ∀ (m : ℤ) (f g : L2Space X ν), ⟪U m f, g⟫_ℂ = ⟪f, U (-m) g⟫_ℂ := by
    intro m f g
    calc ⟪U m f, g⟫_ℂ = ⟪U (-m) (U m f), U (-m) g⟫_ℂ := (hU_inner (-m) (U m f) g).symm
      _ = ⟪U (-m + m) f, U (-m) g⟫_ℂ := by rw [hU_comp]
      _ = ⟪f, U (-m) g⟫_ℂ := by rw [neg_add_cancel, hU_zero]
  let op : L2Space X ν →L[ℂ] L2Space X ν := ((2 * b + 1 : ℂ))⁻¹ • ∑ a ∈ I, U a
  have hop_norm : ‖op‖ ≤ 1 := by
    dsimp only [op]
    rw [norm_smul, norm_inv, show (2 * (b : ℂ) + 1) = ((2 * b + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
    have hsum : ‖∑ a ∈ I, U a‖ ≤ (2 * b + 1 : ℕ) := by
      calc ‖∑ a ∈ I, U a‖ ≤ ∑ a ∈ I, ‖U a‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ I, (1 : ℝ) := Finset.sum_le_sum fun a _ => hU_op_norm a
        _ = (2 * b + 1 : ℕ) := by simp [hI_card]
    calc (((2 * b + 1 : ℕ) : ℝ))⁻¹ * ‖∑ a ∈ I, U a‖
        ≤ (((2 * b + 1 : ℕ) : ℝ))⁻¹ * ((2 * b + 1 : ℕ) : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hop_ae : ∀ f : L2Space X ν, (op f : X → ℂ) =ᵐ[ν] digitAvgFun S d b (f : X → ℂ) := by
    intro f
    have hsum_ae : ∀ s : Finset ℤ,
        ((∑ a ∈ s, U a f : L2Space X ν) : X → ℂ) =ᵐ[ν]
          fun x => ∑ a ∈ s, (f : X → ℂ) (autoPow S (a * (d : ℤ)) x) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
        simpa using hx
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (U a f) (∑ i ∈ s, U i f), hU_ae a f, ih] with x hadd hua hih
        simp only [Pi.add_apply] at hadd
        rw [hadd, hua, hih, Finset.sum_insert ha]
    have h1 : op f = ((2 * b + 1 : ℂ))⁻¹ • ∑ a ∈ I, U a f := by
      dsimp only [op]
      change ((2 * b + 1 : ℂ))⁻¹ • (∑ a ∈ I, U a) f = ((2 * b + 1 : ℂ))⁻¹ • ∑ a ∈ I, U a f
      rw [clm_sum_apply]
    rw [h1]
    filter_upwards [Lp.coeFn_smul ((2 * b + 1 : ℂ))⁻¹ (∑ a ∈ I, U a f), hsum_ae I] with x hsm hs
    rw [hsm]
    simp only [Pi.smul_apply, smul_eq_mul, hs, digitAvgFun, I]
  have hop_ker_ae : ∀ f : L2Space X ν,
      (op f : X → ℂ) =ᵐ[ν] fun x => ∫ y, (f : X → ℂ) y ∂(κ x) := by
    intro f
    let g : X → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hfg : (f : X → ℂ) =ᵐ[ν] g := (Lp.aestronglyMeasurable f).ae_eq_mk
    let Nset : Set X := toMeasurable ν {y | (f : X → ℂ) y ≠ g y}
    have hN_meas : MeasurableSet Nset := measurableSet_toMeasurable _ _
    have hN_zero : ν Nset = 0 := by dsimp only [Nset]; rw [measure_toMeasurable]; exact hfg
    have hfg_all : ∀ᵐ x ∂ν, ∀ a ∈ I, (f : X → ℂ) (autoPow S (a * (d : ℤ)) x) =
        g (autoPow S (a * (d : ℤ)) x) ∧ autoPow S (a * (d : ℤ)) x ∉ Nset := by
      have hball : ∀ᵐ x ∂ν, ∀ a ∈ (I : Set ℤ), (f : X → ℂ) (autoPow S (a * (d : ℤ)) x) =
          g (autoPow S (a * (d : ℤ)) x) ∧ autoPow S (a * (d : ℤ)) x ∉ Nset := by
        rw [ae_ball_iff I.countable_toSet]
        intro a _
        have hmp := autoPow_mp S hS (a * (d : ℤ))
        have h1 := hmp.quasiMeasurePreserving.ae_eq_comp hfg
        have h2 : ∀ᵐ x ∂ν, autoPow S (a * (d : ℤ)) x ∉ Nset := by
          rw [ae_iff]
          have : {x | ¬ autoPow S (a * (d : ℤ)) x ∉ Nset} = autoPow S (a * (d : ℤ)) ⁻¹' Nset := by
            ext x; simp
          rw [this, hmp.measure_preimage hN_meas.nullMeasurableSet, hN_zero]
        filter_upwards [h1, h2] with x hx1 hx2
        exact ⟨hx1, hx2⟩
      filter_upwards [hball] with x hx a ha using hx a ha
    filter_upwards [hop_ae f, hfg_all] with x hx_op hx_all
    rw [hx_op]
    have hdir_ae : ∀ a ∈ I, (f : X → ℂ) =ᵐ[Measure.dirac (autoPow S (a * (d : ℤ)) x)] g := by
      intro a ha
      change Measure.dirac (autoPow S (a * (d : ℤ)) x) {y | ¬ (f : X → ℂ) y = g y} = 0
      refine measure_mono_null (subset_toMeasurable ν {y | (f : X → ℂ) y ≠ g y}) ?_
      rw [Measure.dirac_apply' _ hN_meas, Set.indicator_of_notMem (hx_all a ha).2]
    have hκ_ae : (f : X → ℂ) =ᵐ[κ x] g := by
      change (κ x) {y | ¬ (f : X → ℂ) y = g y} = 0
      simp only [κ, Kernel.coe_mk, Measure.smul_apply, smul_eq_mul, measure_finset_sum_apply']
      have hzero : ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x) {y | ¬ (f : X → ℂ) y = g y} = 0 :=
        Finset.sum_eq_zero fun a ha => hdir_ae a ha
      rw [hzero, mul_zero]
    rw [integral_congr_ae hκ_ae]
    change digitAvgFun S d b (f : X → ℂ) x =
      ∫ y, g y ∂(((2 * b + 1 : ℝ≥0∞))⁻¹ • ∑ a ∈ I, Measure.dirac (autoPow S (a * (d : ℤ)) x))
    rw [integral_smul_measure]
    have hg_int_dir : ∀ a ∈ I, Integrable g (Measure.dirac (autoPow S (a * (d : ℤ)) x)) := by
      intro a _
      refine ⟨hg_sm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_dirac' _ hg_sm.measurable.eNorm]
      exact eNorm_lt_top
    rw [integral_finset_sum_measure' I _ hg_int_dir]
    have htoReal : (((2 * b + 1 : ℝ≥0∞))⁻¹).toReal = ((2 * b + 1 : ℝ))⁻¹ := by
      have hcast : ((2 * b + 1 : ℕ) : ℝ≥0∞) = (2 * (b : ℝ≥0∞) + 1) := by push_cast; rfl
      rw [← hcast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      push_cast; rfl
    rw [htoReal, Complex.real_smul]
    unfold digitAvgFun
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_dirac' g _ hg_sm, (hx_all a ha).1]
  have hop_sa : IsSelfAdjoint op := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    change ⟪op f, g⟫_ℂ = ⟪f, op g⟫_ℂ
    have hop_app : ∀ h : L2Space X ν, op h = ((2 * b + 1 : ℂ))⁻¹ • ∑ a ∈ I, U a h := fun h => by
      dsimp only [op]
      change ((2 * b + 1 : ℂ))⁻¹ • (∑ a ∈ I, U a) h = ((2 * b + 1 : ℂ))⁻¹ • ∑ a ∈ I, U a h
      rw [clm_sum_apply]
    rw [hop_app f, hop_app g, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
    have hconj : (starRingEnd ℂ) (((2 * b + 1 : ℂ))⁻¹) = ((2 * b + 1 : ℂ))⁻¹ := by
      have : ((2 * b + 1 : ℂ))⁻¹ = ((((2 * b + 1 : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.conj_ofReal]
    rw [hconj]
    congr 1
    refine Finset.sum_nbij (fun a => -a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [I, Finset.mem_coe, Finset.mem_Icc] at ha ⊢; omega
    · intro a1 _ a2 _ h; exact neg_inj.mp h
    · intro a ha
      refine ⟨-a, ?_, neg_neg a⟩
      simp only [I, Finset.mem_coe, Finset.mem_Icc] at ha ⊢; omega
    · intro a _
      exact hU_adj a f g
  -- Prove -(1/2) * ‖f‖^2 ≤ Re ⟪op f, f⟫_ℂ via finite DFT + dirichletMean_bounds!
  have hop_low : ∀ f : L2Space X ν, -(1 / 2 : ℝ) * ‖f‖ ^ 2 ≤ RCLike.re ⟪op f, f⟫_ℂ := by
    intro f
    have hN_bound : ∀ N : ℕ, b ≤ N → 1 ≤ N →
        -(1 / 2 : ℝ) * (N : ℝ) * ‖f‖ ^ 2 ≤
          (N : ℝ) * RCLike.re ⟪op f, f⟫_ℂ + (b : ℝ) * ‖f‖ ^ 2 := by
      intro N hNb hN1
      let M : ℕ := N + b + 1
      have hM_pos : 0 < M := by omega
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      let t : Fin M → ℝ := fun k => 2 * Real.pi * (k.1 : ℝ) / (M : ℝ)
      let g : Fin M → L2Space X ν := fun k =>
        ∑ n ∈ Finset.range N, (Complex.exp (Complex.I * ((n : ℝ) * t k : ℝ))) • (U (n : ℤ) f)
      -- Lower bound using dirichletMean_bounds
      have hlow_sum : -(1 / 2 : ℝ) * (((M : ℝ))⁻¹ * ∑ k : Fin M, ‖g k‖ ^ 2) ≤
          ((M : ℝ))⁻¹ * ∑ k : Fin M, dirichletMean b (t k) * ‖g k‖ ^ 2 := by
        rw [mul_left_comm, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.mpr hM_rpos.le)
        have hd := (dirichletMean_bounds b (t k)).1
        nlinarith [sq_nonneg ‖g k‖]
      -- Compute M⁻¹ ∑_k ‖g k‖^2 = N * ‖f‖^2 via DFT orthogonality
      have hsq_inner : ∀ v : L2Space X ν, ((‖v‖ : ℂ) ^ 2) = ⟪v, v⟫_ℂ := fun v => by
        simpa [RCLike.ofReal_eq_complex_ofReal] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      have hparseval : ((M : ℝ))⁻¹ * ∑ k : Fin M, ‖g k‖ ^ 2 = (N : ℝ) * ‖f‖ ^ 2 := by
        have hcomplex : ((∑ k : Fin M, ‖g k‖ ^ 2 : ℝ) : ℂ) = ((M : ℂ) * ((N : ℂ) * ((‖f‖ ^ 2 : ℝ) : ℂ))) := by
          push_cast
          have hgk : ∀ k : Fin M, ((‖g k‖ : ℂ) ^ 2) =
              ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
                Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ)) : ℝ) / (M : ℝ) : ℝ) : ℂ)) *
                  ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ := by
            intro k
            rw [hsq_inner]
            dsimp only [g]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [inner_smul_left, inner_smul_right]
            rw [← Complex.exp_conj]
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
            rw [← mul_assoc, ← Complex.exp_add]
            congr 1
            congr 1
            dsimp only [t]
            simp only [Int.cast_sub, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_div,
              Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_sub, Complex.ofReal_ofNat]
            ring
          simp_rw [hgk]
          rw [Finset.sum_comm]
          trans ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
              (∑ k : Fin M, Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ)) : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
                ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
          · have hdiag : ∀ n ∈ Finset.range N,
                ∑ m ∈ Finset.range N,
                  (∑ k : Fin M, Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ)) : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
                    ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ =
                  (M : ℂ) * ((‖f‖ : ℂ) ^ 2) := by
              intro n hn
              have hterms : ∀ m ∈ Finset.range N,
                  (∑ k : Fin M, Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ)) : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
                    ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ =
                  if m = n then (M : ℂ) * ((‖f‖ : ℂ) ^ 2) else 0 := by
                intro m hm
                have hlt : ((m : ℤ) - (n : ℤ)).natAbs < M := by
                  have hn' := Finset.mem_range.mp hn
                  have hm' := Finset.mem_range.mp hm
                  omega
                have hgeom := geom_sum_root_unity M hM_pos ((m : ℤ) - (n : ℤ)) hlt
                simp only [Int.cast_sub] at hgeom
                rw [hgeom]
                by_cases hmn : m = n
                · subst hmn
                  rw [sub_self, if_pos rfl, if_pos rfl, hU_inner, ← hsq_inner]
                · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
                  rw [if_neg hne, zero_mul, if_neg hmn]
              rw [Finset.sum_congr rfl hterms, Finset.sum_ite_eq' (Finset.range N) n, if_pos hn]
            rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
        have hre := congrArg Complex.re hcomplex
        rw [Complex.ofReal_re] at hre
        have hre_rhs : Complex.re ((M : ℂ) * ((N : ℂ) * ((‖f‖ ^ 2 : ℝ) : ℂ))) = (M : ℝ) * ((N : ℝ) * ‖f‖ ^ 2) := by
          have hM' : (M : ℂ) = ((M : ℝ) : ℂ) := by push_cast; rfl
          have hN' : (N : ℂ) = ((N : ℝ) : ℂ) := by push_cast; rfl
          rw [hM', hN', Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
        rw [hre_rhs] at hre
        rw [hre, ← mul_assoc, inv_mul_cancel₀ hM_rpos.ne', one_mul]
      -- Compute M⁻¹ ∑_k dirichletMean b (t k) * ‖g k‖^2
      have hdir_exact : ((M : ℝ))⁻¹ * ∑ k : Fin M, dirichletMean b (t k) * ‖g k‖ ^ 2 =
          ((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, ((N - a.natAbs : ℕ) : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ := by
        have hdir_complex : ∀ x : ℝ, ((dirichletMean b x : ℝ) : ℂ) =
            ((2 * b + 1 : ℂ))⁻¹ * ∑ a ∈ I, Complex.exp (Complex.I * (((a : ℝ) * x : ℝ) : ℂ)) := by
          intro x
          unfold dirichletMean
          have hsin0 : ∑ a ∈ I, Real.sin ((a : ℝ) * x) = 0 := by
            have hneg : ∑ a ∈ I, Real.sin ((a : ℝ) * x) = ∑ a ∈ I, -Real.sin ((a : ℝ) * x) := by
              refine Finset.sum_nbij (fun a => -a) ?_ ?_ ?_ ?_
              · intro a ha; simp only [I, Finset.mem_coe, Finset.mem_Icc] at ha ⊢; omega
              · intro a1 _ a2 _ h; exact neg_inj.mp h
              · intro a ha; refine ⟨-a, ?_, neg_neg a⟩; simp only [I, Finset.mem_coe, Finset.mem_Icc] at ha ⊢; omega
              · intro a _; rw [Int.cast_neg, neg_mul, Real.sin_neg, neg_neg]
            rw [Finset.sum_neg_distrib] at hneg
            linarith
          have hsum_exp : ∑ a ∈ I, Complex.exp (Complex.I * (((a : ℝ) * x : ℝ) : ℂ)) =
              ((∑ a ∈ I, Real.cos ((a : ℝ) * x) : ℝ) : ℂ) := by
            have h1 : ∀ a : ℤ, Complex.exp (Complex.I * (((a : ℝ) * x : ℝ) : ℂ)) =
                (Real.cos ((a : ℝ) * x) : ℂ) + (Real.sin ((a : ℝ) * x) : ℂ) * Complex.I := by
              intro a
              rw [mul_comm Complex.I, Complex.exp_mul_I]
              rw [Complex.ofReal_cos, Complex.ofReal_sin]
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
            rw [hsin0, Complex.ofReal_zero, zero_mul, add_zero]
          rw [hsum_exp]
          push_cast
          rfl
        have hcomplex : ((∑ k : Fin M, dirichletMean b (t k) * ‖g k‖ ^ 2 : ℝ) : ℂ) =
            (M : ℂ) * (((2 * b + 1 : ℂ))⁻¹ * ∑ a ∈ I, ((N - a.natAbs : ℕ) : ℂ) * ⟪U a f, f⟫_ℂ) := by
          have hterm_k : ∀ k : Fin M, ((dirichletMean b (t k) : ℝ) : ℂ) * ((‖g k‖ : ℂ) ^ 2) =
              ((2 * b + 1 : ℂ))⁻¹ * ∑ a ∈ I, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
                Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ) + a) : ℝ) / (M : ℝ) : ℝ) : ℂ)) *
                  ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ := by
            intro k
            rw [hdir_complex (t k), hsq_inner]
            rw [mul_assoc]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [g]
            rw [sum_inner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [inner_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [inner_smul_left, inner_smul_right]
            rw [← Complex.exp_conj]
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
            rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            congr 1
            dsimp only [t]
            simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Complex.ofReal_mul,
              Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast,
              Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat]
            ring
          rw [Complex.ofReal_sum]
          have hterm_k' : ∀ k : Fin M, ((dirichletMean b (t k) * ‖g k‖ ^ 2 : ℝ) : ℂ) =
              ((2 * b + 1 : ℂ))⁻¹ * ∑ a ∈ I, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
                Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ) + a) : ℝ) / (M : ℝ) : ℝ) : ℂ)) *
                  ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ := fun k => by
            rw [Complex.ofReal_mul, Complex.ofReal_pow]; exact hterm_k k
          simp_rw [hterm_k', ← Finset.mul_sum]
          rw [mul_left_comm]
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_abs : a.natAbs ≤ b := by
            simp only [I, Finset.mem_Icc] at ha; omega
          -- Swap k inside n, m
          have hswap :
              ∑ k : Fin M, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
                Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ) + a) : ℝ) / (M : ℝ) : ℝ) : ℂ)) *
                  ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ =
              ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
                (∑ k : Fin M, Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ) + a) : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
                  ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
          rw [hswap]
          have hinner_eval : ∀ n ∈ Finset.range N,
              ∑ m ∈ Finset.range N,
                (∑ k : Fin M, Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ) + a) : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
                  ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ =
              if 0 ≤ (n : ℤ) - a ∧ (n : ℤ) - a < (N : ℤ) then (M : ℂ) * ⟪U a f, f⟫_ℂ else 0 := by
            intro n hn
            have hn' := Finset.mem_range.mp hn
            have hterms : ∀ m ∈ Finset.range N,
                (∑ k : Fin M, Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (((m : ℤ) - (n : ℤ) + a) : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
                  ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ =
                if (m : ℤ) = (n : ℤ) - a then (M : ℂ) * ⟪U a f, f⟫_ℂ else 0 := by
              intro m hm
              have hm' := Finset.mem_range.mp hm
              have hlt : ((m : ℤ) - (n : ℤ) + a).natAbs < M := by omega
              have hgeom := geom_sum_root_unity M hM_pos ((m : ℤ) - (n : ℤ) + a) hlt
              simp only [Int.cast_add, Int.cast_sub] at hgeom
              rw [hgeom]
              by_cases hcond : (m : ℤ) - (n : ℤ) + a = 0
              · have hmeq : (m : ℤ) = (n : ℤ) - a := by omega
                rw [if_pos hcond, if_pos hmeq]
                congr 1
                have hinner_eq : ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ = ⟪U a f, f⟫_ℂ := by
                  calc ⟪U (n : ℤ) f, U (m : ℤ) f⟫_ℂ
                      = ⟪U (-(m : ℤ)) (U (n : ℤ) f), U (-(m : ℤ)) (U (m : ℤ) f)⟫_ℂ := (hU_inner _ _ _).symm
                    _ = ⟪U (-(m : ℤ) + (n : ℤ)) f, U (-(m : ℤ) + (m : ℤ)) f⟫_ℂ := by rw [hU_comp, hU_comp]
                    _ = ⟪U a f, f⟫_ℂ := by
                        rw [neg_add_cancel, hU_zero, show -(m : ℤ) + (n : ℤ) = a by omega]
                exact hinner_eq
              · have hmne : (m : ℤ) ≠ (n : ℤ) - a := by omega
                rw [if_neg hcond, zero_mul, if_neg hmne]
            rw [Finset.sum_congr rfl hterms]
            split_ifs with hrange
            · have hm0 : ((n : ℤ) - a).toNat ∈ Finset.range N := by
                rw [Finset.mem_range]; omega
              rw [Finset.sum_eq_single (((n : ℤ) - a).toNat)]
              · have hcast : ((((n : ℤ) - a).toNat : ℕ) : ℤ) = (n : ℤ) - a :=
                  Int.toNat_of_nonneg hrange.1
                rw [if_pos hcast]
              · intro m _ hne
                have hmne : (m : ℤ) ≠ (n : ℤ) - a := by omega
                rw [if_neg hmne]
              · intro hnot; exact absurd hm0 hnot
            · refine Finset.sum_eq_zero fun m hm => ?_
              have hm' := Finset.mem_range.mp hm
              have hmne : (m : ℤ) ≠ (n : ℤ) - a := by omega
              rw [if_neg hmne]
          rw [Finset.sum_congr rfl hinner_eval, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard_filt : ((Finset.range N).filter (fun n : ℕ => 0 ≤ (n : ℤ) - a ∧ (n : ℤ) - a < (N : ℤ))).card =
              N - a.natAbs := by
            by_cases ha0 : 0 ≤ a
            · have hfilt : (Finset.range N).filter (fun n : ℕ => 0 ≤ (n : ℤ) - a ∧ (n : ℤ) - a < (N : ℤ)) =
                  Finset.Ico a.natAbs N := by
                ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
              rw [hfilt, Nat.card_Ico]
            · have hfilt : (Finset.range N).filter (fun n : ℕ => 0 ≤ (n : ℤ) - a ∧ (n : ℤ) - a < (N : ℤ)) =
                  Finset.range (N - a.natAbs) := by
                ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfilt, Finset.card_range]
          rw [hcard_filt]
          ring
        have hre := congrArg Complex.re hcomplex
        simp only [Complex.ofReal_re] at hre
        have hre_rhs :
            Complex.re ((M : ℂ) * (((2 * b + 1 : ℂ))⁻¹ * ∑ a ∈ I, ((N - a.natAbs : ℕ) : ℂ) * ⟪U a f, f⟫_ℂ)) =
            (M : ℝ) * (((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, ((N - a.natAbs : ℕ) : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ) := by
          have hcastM : (M : ℂ) = ((M : ℝ) : ℂ) := by push_cast; rfl
          have hcastD : ((2 * b + 1 : ℂ))⁻¹ = ((((2 * b + 1 : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [hcastM, hcastD, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
          congr 2
          refine Finset.sum_congr rfl fun a _ => ?_
          have hcastN : ((N - a.natAbs : ℕ) : ℂ) = (((N - a.natAbs : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [hcastN, Complex.re_ofReal_mul]
          rfl
        rw [hre_rhs] at hre
        rw [hre, ← mul_assoc, inv_mul_cancel₀ hM_rpos.ne', one_mul]
      -- Combine hlow_sum, hparseval, hdir_exact!
      rw [hparseval, hdir_exact] at hlow_sum
      have hop_re : RCLike.re ⟪op f, f⟫_ℂ =
          ((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, RCLike.re ⟪U a f, f⟫_ℂ := by
        have hop_app : op f = ((2 * b + 1 : ℂ))⁻¹ • ∑ a ∈ I, U a f := by
          dsimp only [op]
          change ((2 * b + 1 : ℂ))⁻¹ • (∑ a ∈ I, U a) f = ((2 * b + 1 : ℂ))⁻¹ • ∑ a ∈ I, U a f
          rw [clm_sum_apply]
        rw [hop_app, inner_smul_left, sum_inner]
        have hconj : (starRingEnd ℂ) (((2 * b + 1 : ℂ))⁻¹) = ((((2 * b + 1 : ℝ))⁻¹ : ℝ) : ℂ) := by
          have : ((2 * b + 1 : ℂ))⁻¹ = ((((2 * b + 1 : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.conj_ofReal]
        rw [hconj]
        change Complex.re (((((2 * b + 1 : ℝ))⁻¹ : ℝ) : ℂ) * ∑ a ∈ I, ⟪U a f, f⟫_ℂ) = _
        rw [Complex.re_ofReal_mul, Complex.re_sum]
        rfl
      have hdiff : ((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, ((N - a.natAbs : ℕ) : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ ≤
          (N : ℝ) * RCLike.re ⟪op f, f⟫_ℂ + (b : ℝ) * ‖f‖ ^ 2 := by
        rw [hop_re]
        have hrewrite :
            ((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, ((N - a.natAbs : ℕ) : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ =
            (N : ℝ) * (((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, RCLike.re ⟪U a f, f⟫_ℂ) -
            ((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, (a.natAbs : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ := by
          have hsub : ∀ a ∈ I, ((N - a.natAbs : ℕ) : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ =
              (N : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ - (a.natAbs : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ := by
            intro a ha
            have hle : a.natAbs ≤ N := by
              simp only [I, Finset.mem_Icc] at ha; omega
            rw [Nat.cast_sub hle, sub_mul]
          rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
          ring
        rw [hrewrite]
        have herr : -(((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, (a.natAbs : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ) ≤
            (b : ℝ) * ‖f‖ ^ 2 := by
          have h1 : ∑ a ∈ I, -((a.natAbs : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ) ≤
              ∑ _a ∈ I, (b : ℝ) * ‖f‖ ^ 2 := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_le : (a.natAbs : ℝ) ≤ (b : ℝ) := by
              have : a.natAbs ≤ b := by simp only [I, Finset.mem_Icc] at ha; omega
              exact_mod_cast this
            have hcs : |RCLike.re ⟪U a f, f⟫_ℂ| ≤ ‖f‖ ^ 2 := by
              calc |RCLike.re ⟪U a f, f⟫_ℂ| ≤ ‖⟪U a f, f⟫_ℂ‖ := RCLike.abs_re_le_norm _
                _ ≤ ‖U a f‖ * ‖f‖ := norm_inner_le_norm _ _
                _ = ‖f‖ ^ 2 := by rw [hU_norm, sq]
            have hneg_le : -RCLike.re ⟪U a f, f⟫_ℂ ≤ ‖f‖ ^ 2 := (neg_le_abs _).trans hcs
            calc -((a.natAbs : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ)
                = (a.natAbs : ℝ) * (-RCLike.re ⟪U a f, f⟫_ℂ) := by ring
              _ ≤ (b : ℝ) * ‖f‖ ^ 2 := by
                  nlinarith [sq_nonneg ‖f‖, Nat.cast_nonneg (α := ℝ) a.natAbs]
          rw [Finset.sum_const, hI_card, nsmul_eq_mul, Finset.sum_neg_distrib] at h1
          have hcast : ((2 * b + 1 : ℕ) : ℝ) = (2 * b + 1 : ℝ) := by push_cast; rfl
          rw [hcast] at h1
          calc -(((2 * b + 1 : ℝ))⁻¹ * ∑ a ∈ I, (a.natAbs : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ)
              = ((2 * b + 1 : ℝ))⁻¹ * (-∑ a ∈ I, (a.natAbs : ℝ) * RCLike.re ⟪U a f, f⟫_ℂ) := by ring
            _ ≤ ((2 * b + 1 : ℝ))⁻¹ * ((2 * b + 1 : ℝ) * ((b : ℝ) * ‖f‖ ^ 2)) := by gcongr
            _ = (b : ℝ) * ‖f‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
        linarith
      linarith
    by_contra hlt
    push_neg at hlt
    set gap : ℝ := -(1 / 2 : ℝ) * ‖f‖ ^ 2 - RCLike.re ⟪op f, f⟫_ℂ
    have hgap : 0 < gap := sub_pos.mpr hlt
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((b : ℝ) * ‖f‖ ^ 2 / gap)
    let N : ℕ := max (max b 1) N0
    have hNb : b ≤ N := le_trans (le_max_left b 1) (le_max_left _ _)
    have hN1 : 1 ≤ N := le_trans (le_max_right b 1) (le_max_left _ _)
    have hN_gt : (b : ℝ) * ‖f‖ ^ 2 / gap < (N : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right (max b 1) N0)
    have h1 := hN_bound N hNb hN1
    have h2 : (b : ℝ) * ‖f‖ ^ 2 < (N : ℝ) * gap := (div_lt_iff₀ hgap).mp hN_gt
    dsimp only [gap] at h2
    linarith
  have hspec : SpectrumInIcc op (1 / 2) := by
    refine ⟨hop_sa, ?_⟩
    have hsub := spectrum_subset_Icc_of_selfAdjoint_quad hop_sa hop_norm hop_low
    have heq : (-1 + (1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
    rwa [heq]
  exact ⟨{
    kernel := κ
    isMarkov := hκ_markov
    preserves := hκ_pres
    op := op
    op_norm_le := hop_norm
    op_ae_eq := hop_ker_ae
  }, hspec, hop_ae⟩

private lemma tailProd_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℕ → H →L[ℂ] H)
    (hcomm : ∀ i j, A i * A j = A j * A i) {m K n : ℕ} (hmK : m ≤ K) (hKn : K ≤ n) :
    tailProd A m K * tailProd A K n = tailProd A m n := by
  induction n, hKn using Nat.le_induction with
  | base =>
    simp [tailProd, opProd]
  | succ n hKn ih =>
    have h1 : tailProd A K (n + 1) = tailProd A K n * A n := by
      unfold tailProd
      rw [show n + 1 - K = (n - K) + 1 by omega, opProd, show K + (n - K) = n by omega]
    have h2 : tailProd A m (n + 1) = tailProd A m n * A n := by
      unfold tailProd
      rw [show n + 1 - m = (n - m) + 1 by omega, opProd, show m + (n - m) = n by omega]
    rw [h1, h2, ← mul_assoc, ih]

private lemma opProd_rev_eq_tailProd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℕ → H →L[ℂ] H)
    (hcomm : ∀ i j, A i * A j = A j * A i) (K : ℕ) :
    ∀ j ≤ K, opProd (fun l => if l < K then A (K - 1 - l) else A 0) j = tailProd A (K - j) K := by
  intro j hj
  induction j with
  | zero => simp [tailProd, opProd]
  | succ j ih =>
    have hjK : j < K := by omega
    rw [opProd, if_pos hjK, ih (by omega)]
    have hmul : tailProd A (K - j) K * A (K - 1 - j) =
        A (K - 1 - j) * tailProd A (K - j) K := by
      unfold tailProd
      have hcomm_p : ∀ r : ℕ, opProd (fun l => A ((K - j) + l)) r * A (K - 1 - j) =
          A (K - 1 - j) * opProd (fun l => A ((K - j) + l)) r := by
        intro r
        induction r with
        | zero => simp [opProd]
        | succ r ihr =>
          simp only [opProd]
          rw [mul_assoc, hcomm ((K - j) + r) (K - 1 - j), ← mul_assoc, ihr, mul_assoc]
      exact hcomm_p (K - (K - j))
    rw [hmul]
    have hleft : A (K - 1 - j) * tailProd A (K - j) K = tailProd A (K - (j + 1)) K := by
      have hstep : tailProd A (K - (j + 1)) (K - j) = A (K - 1 - j) := by
        unfold tailProd
        rw [show K - j - (K - (j + 1)) = 1 by omega, opProd, opProd, one_mul]
        congr 1; omega
      rw [← hstep]
      exact tailProd_mul A hcomm (by omega) (by omega)
    exact hleft

private lemma rVariationOn_Ici_eq {E : Type*} [NormedAddCommGroup E] (r : ℝ)
    (u : ℕ → E) (m : ℕ) :
    rVariationOn r u {n | m ≤ n} = rVariation r (fun k => u (m + k)) := by
  unfold rVariation rVariationOn
  apply le_antisymm
  · refine iSup₂_le fun l c => ?_
    refine le_iSup₂_of_le l {
      idx := fun j => c.idx j - m
      strictMono := fun i j hij => by
        have h1 : m ≤ c.idx i := c.mem i
        have h2 : c.idx i < c.idx j := c.strictMono hij
        exact Nat.sub_lt_sub_right h1 h2
      mem := fun _ => Set.mem_univ _
    } ?_
    refine le_of_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    have h1 : m + (c.idx j.castSucc - m) = c.idx j.castSucc := by
      have hm : m ≤ c.idx j.castSucc := c.mem j.castSucc; omega
    have h2 : m + (c.idx j.succ - m) = c.idx j.succ := by
      have hm : m ≤ c.idx j.succ := c.mem j.succ; omega
    rw [h1, h2]
  · refine iSup₂_le fun l c => ?_
    refine le_iSup₂_of_le l {
      idx := fun j => m + c.idx j
      strictMono := fun i j hij => Nat.add_lt_add_left (c.strictMono hij) m
      mem := fun j => Nat.le_add_right m (c.idx j)
    } le_rfl

private lemma jumpCountOn_Ici_eq {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (m : ℕ) (lam : ℝ) :
    jumpCountOn u {n | m ≤ n} lam = jumpCountOn (fun k => u (m + k)) Set.univ lam := by
  unfold jumpCountOn
  apply le_antisymm
  · refine iSup₂_le fun l ⟨c⟩ => ?_
    refine le_iSup₂_of_le l ⟨{
      left := fun j => c.left j - m
      right := fun j => c.right j - m
      left_mem := fun _ => Set.mem_univ _
      right_mem := fun _ => Set.mem_univ _
      lt_pair := fun j => by
        have h1 : m ≤ c.left j := c.left_mem j
        have h2 := c.lt_pair j
        omega
      ordered := fun j hj => by
        have h1 : m ≤ c.right j := c.right_mem j
        have h2 := c.ordered j hj
        omega
      large := fun j => by
        have h1 : m + (c.left j - m) = c.left j := by have hm : m ≤ c.left j := c.left_mem j; omega
        have h2 : m + (c.right j - m) = c.right j := by have hm : m ≤ c.right j := c.right_mem j; omega
        rw [h1, h2]
        exact c.large j
    }⟩ le_rfl
  · refine iSup₂_le fun l ⟨c⟩ => ?_
    refine le_iSup₂_of_le l ⟨{
      left := fun j => m + c.left j
      right := fun j => m + c.right j
      left_mem := fun j => Nat.le_add_right m (c.left j)
      right_mem := fun j => Nat.le_add_right m (c.right j)
      lt_pair := fun j => Nat.add_lt_add_left (c.lt_pair j) m
      ordered := fun j hj => Nat.add_le_add_left (c.ordered j hj) m
      large := c.large
    }⟩ le_rfl

private lemma rVariationFin_rev {E : Type*} [NormedAddCommGroup E] (r : ℝ)
    (u : ℕ → E) (K : ℕ) :
    rVariationFin r u K = rVariationFin r (fun j => u (K - j)) K := by
  have hle : ∀ (a : ℕ → E), rVariationFin r a K ≤ rVariationFin r (fun j => a (K - j)) K := by
    intro a
    unfold rVariationFin rVariationOn
    refine iSup₂_le fun l c => ?_
    let c' : IncChain (Set.Iic K) l := {
      idx := fun j => K - c.idx (Fin.rev j)
      strictMono := fun i j hij => by
        have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
        have hlt : c.idx (Fin.rev j) < c.idx (Fin.rev i) := c.strictMono hrev
        have hle1 : c.idx (Fin.rev i) ≤ K := c.mem (Fin.rev i)
        exact Nat.sub_lt_sub_left (lt_of_lt_of_le hlt hle1) hlt
      mem := fun j => Nat.sub_le K _
    }
    refine le_iSup₂_of_le l c' ?_
    refine le_of_eq ?_
    congr 2
    refine Finset.sum_nbij (fun j : Fin l => Fin.rev j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j _ => ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩) fun j _ => ?_
    have h1 : K - (K - c.idx (Fin.rev (Fin.rev j).succ)) = c.idx j.castSucc := by
      have hidx : Fin.rev (Fin.rev j).succ = j.castSucc := by
        ext
        have hj := j.2
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hidx]
      have hmem : c.idx j.castSucc ≤ K := c.mem j.castSucc
      omega
    have h2 : K - (K - c.idx (Fin.rev (Fin.rev j).castSucc)) = c.idx j.succ := by
      have hidx : Fin.rev (Fin.rev j).castSucc = j.succ := by
        ext
        have hj := j.2
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hidx]
      have hmem : c.idx j.succ ≤ K := c.mem j.succ
      omega
    dsimp only [c']
    rw [h1, h2, norm_sub_rev]
  refine le_antisymm (hle u) ?_
  have h2 := hle (fun j => u (K - j))
  refine h2.trans (le_of_eq ?_)
  unfold rVariationFin
  refine rVariationOn_congr r fun n hn => ?_
  have hn' : n ≤ K := hn
  congr 1; omega

private lemma enat_cast_mono {a b : ℕ∞} (h : a ≤ b) : (a : ℝ≥0∞) ≤ (b : ℝ≥0∞) := by
  cases a with
  | top =>
    have hb : b = ⊤ := top_unique h
    subst hb
    simp
  | coe m =>
    cases b with
    | top => simp
    | coe n =>
      have hmn : m ≤ n := by exact_mod_cast h
      simp [hmn]

private lemma jumpCountOn_congr_Iic {E : Type*} [NormedAddCommGroup E]
    {u v : ℕ → E} {K : ℕ} (h : ∀ n ≤ K, u n = v n) (lam : ℝ) :
    jumpCountOn u (Set.Iic K) lam = jumpCountOn v (Set.Iic K) lam := by
  have hdir : ∀ (a b : ℕ → E), (∀ n ≤ K, a n = b n) →
      jumpCountOn a (Set.Iic K) lam ≤ jumpCountOn b (Set.Iic K) lam := by
    intro a b hab
    refine iSup₂_le fun m ⟨c⟩ => ?_
    refine le_iSup₂_of_le m ⟨{
      left := c.left
      right := c.right
      left_mem := c.left_mem
      right_mem := c.right_mem
      lt_pair := c.lt_pair
      ordered := c.ordered
      large := fun j => by
        rw [← hab _ (c.right_mem j), ← hab _ (c.left_mem j)]
        exact c.large j
    }⟩ le_rfl
  exact le_antisymm (hdir u v h) (hdir v u fun n hn => (h n hn).symm)

private lemma jumpCountOn_rev_Iic' {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (K : ℕ) (lam : ℝ) :
    jumpCountOn u (Set.Iic K) lam = jumpCountOn (fun j => u (K - j)) (Set.Iic K) lam := by
  have hle : ∀ (a : ℕ → E),
      jumpCountOn a (Set.Iic K) lam ≤ jumpCountOn (fun j => a (K - j)) (Set.Iic K) lam := by
    intro a
    unfold jumpCountOn
    refine iSup₂_le fun m ⟨c⟩ => ?_
    refine le_iSup₂_of_le m ⟨{
      left := fun j => K - c.right (Fin.rev j)
      right := fun j => K - c.left (Fin.rev j)
      left_mem := fun _ => Nat.sub_le K _
      right_mem := fun _ => Nat.sub_le K _
      lt_pair := fun j => by
        have h1 := c.lt_pair (Fin.rev j)
        have h2 : c.right (Fin.rev j) ≤ K := c.right_mem (Fin.rev j)
        omega
      ordered := fun j hj => by
        have hrev_lt : (⟨m - 1 - (j.1 + 1), by omega⟩ : Fin m).1 + 1 = (Fin.rev j).1 := by
          simp only [Fin.val_rev]; omega
        have hord := c.ordered ⟨m - 1 - (j.1 + 1), by omega⟩ (by omega)
        have hfin : (⟨(⟨m - 1 - (j.1 + 1), by omega⟩ : Fin m).1 + 1, by omega⟩ : Fin m) = Fin.rev j := by
          ext; exact hrev_lt
        rw [hfin] at hord
        have hfin2 : Fin.rev ⟨j.1 + 1, hj⟩ = ⟨m - 1 - (j.1 + 1), by omega⟩ := by
          ext; simp only [Fin.val_rev]; omega
        rw [hfin2]
        have hmem : c.right (Fin.rev j) ≤ K := c.right_mem (Fin.rev j)
        have hmem2 : c.right ⟨m - 1 - (j.1 + 1), by omega⟩ ≤ K := c.right_mem _
        have hord' : c.right ⟨m - 1 - (j.1 + 1), by omega⟩ ≤ c.left (Fin.rev j) := hord
        have hltp : c.left (Fin.rev j) < c.right (Fin.rev j) := c.lt_pair (Fin.rev j)
        exact Nat.sub_le_sub_left hord' K
      large := fun j => by
        have h1 : K - (K - c.left (Fin.rev j)) = c.left (Fin.rev j) := by
          have hm : c.left (Fin.rev j) ≤ K := c.left_mem (Fin.rev j); omega
        have h2 : K - (K - c.right (Fin.rev j)) = c.right (Fin.rev j) := by
          have hm : c.right (Fin.rev j) ≤ K := c.right_mem (Fin.rev j); omega
        rw [h1, h2, norm_sub_rev]
        exact c.large (Fin.rev j)
    }⟩ le_rfl
  refine le_antisymm (hle u) ?_
  refine (hle (fun j => u (K - j))).trans (le_of_eq ?_)
  exact jumpCountOn_congr_Iic (fun n hn => by congr 1; omega) lam

private lemma ae_tendsto_eq_L2_limit {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (u : ℕ → L2Space X ν) (g : L2Space X ν)
    (hl2 : Tendsto u atTop (𝓝 g))
    (hae : ∀ᵐ x ∂ν, ∃ L : ℂ, Tendsto (fun n => (u n : X → ℂ) x) atTop (𝓝 L)) :
    ∀ᵐ x ∂ν, Tendsto (fun n => (u n : X → ℂ) x) atTop (𝓝 ((g : X → ℂ) x)) := by
  have hmeas : TendstoInMeasure ν (fun n => (u n : X → ℂ)) atTop (g : X → ℂ) := by
    have h0 : Tendsto (fun n => eLpNorm ((u n : X → ℂ) - (g : X → ℂ)) 2 ν) atTop (𝓝 0) := by
      have hsub : ∀ n, eLpNorm ((u n : X → ℂ) - (g : X → ℂ)) 2 ν = ENNReal.ofReal ‖u n - g‖ := by
        intro n
        rw [Lp.norm_def (u n - g), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        exact eLpNorm_congr_ae (Lp.coeFn_sub (u n) g).symm
      simp_rw [hsub]
      have hnorm0 : Tendsto (fun n => ‖u n - g‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hl2)
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h0
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae, hns_ae] with x ⟨L, hL⟩ hsub
  have hLsub : Tendsto (fun k => (u (ns k) : X → ℂ) x) atTop (𝓝 L) :=
    hL.comp hns_mono.tendsto_atTop
  have hLeq : L = (g : X → ℂ) x := tendsto_nhds_unique hLsub hsub
  rwa [← hLeq]

/-- **Theorem (`CT:Theorem 4`, convergence, variation, and jump bounds):**
For any commuting sequence of self-adjoint Markov operators `A_s` with `SpectrumInIcc (A_s).op (1/2)`
(in particular the digit-round operators `H_{m,n} = ∏_{s=m}^n A_s` with `δ = 1/2`),
for every `f ∈ L^2(ν)`:
1. For each `m`, `H_{m,n} f` converges a.e. and in `L^2` to a limit `H_{m,∞} f` as `n → ∞`,
   and `H_{m,∞} f` converges a.e. and in `L^2` as `m → ∞`.
2. Uniform `r`-variation bound (`r > 2`):
   `sup_m ‖V^r(H_{m,n} f : n ≥ m)‖_2 + ‖V^r(H_{m,∞} f : m ≥ 0)‖_2 ≤ 16 * M.C_lep * √(r/(r-2)) * ‖f‖_2`.
3. Uniform `L^2` jump bound (`CT:Theorem 7`):
   `sup_m J_2(H_{m,n} f : n ≥ m) + J_2(H_{m,∞} f : m ≥ 0) ≤ 64 * ‖f‖_2`. -/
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
  intro H
  have hδ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  -- Step 1: For each m, apply ct_theorem_1 and ct_theorem_7_reversible to the shifted sequence j ↦ A (m + j)
  have hshift_data : ∀ m : ℕ,
      ∃ g : L2Space X ν,
        (∀ᵐ x ∂ν, Tendsto (fun n => (H m n : X → ℂ) x) atTop (𝓝 ((g : X → ℂ) x))) ∧
        Tendsto (fun n => H m n) atTop (𝓝 g) ∧
        (∀ r : ℝ, 2 < r →
          (∫⁻ x, (rVariationOn r (fun n => (H m n : X → ℂ) x) {n | m ≤ n}) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
            ≤ ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖)) ∧
        jumpSeminorm2On ν (fun n x => (H m n : X → ℂ) x) {n | m ≤ n} ≤ ENNReal.ofReal (32 * ‖f‖) := by
    intro m
    let Am : ℕ → MarkovOp ν := fun j => A (m + j)
    have hm_comm : ∀ i j, (Am i).op * (Am j).op = (Am j).op * (Am i).op :=
      fun i j => hcomm (m + i) (m + j)
    have hm_spec : ∀ j, SpectrumInIcc (Am j).op (1 / 2) := fun j => hspec (m + j)
    obtain ⟨_, hvar, hae, ⟨g, hl2⟩⟩ := ct_theorem_1 R M Am hδ0 hδ1 hm_comm hm_spec f
    have hjmp := ct_theorem_7_reversible R Am hδ0 hδ1 hm_comm hm_spec f
    have hPm_eq : ∀ k : ℕ, opProd (fun j => (Am j).op) k f = H m (m + k) := fun k => by
      simp only [H, tailProd, Am, Nat.add_sub_cancel_left]
    have hae_g := ae_tendsto_eq_L2_limit (fun k => opProd (fun j => (Am j).op) k f) g hl2 hae
    have hl2_H : Tendsto (fun n => H m n) atTop (𝓝 g) := by
      rw [← tendsto_add_atTop_iff_nat m]
      have hrew : (fun n => H m (n + m)) = fun k => opProd (fun j => (Am j).op) k f := by
        funext k; rw [add_comm, hPm_eq]
      rw [hrew]; exact hl2
    have hae_H : ∀ᵐ x ∂ν, Tendsto (fun n => (H m n : X → ℂ) x) atTop (𝓝 ((g : X → ℂ) x)) := by
      filter_upwards [hae_g] with x hx
      rw [← tendsto_add_atTop_iff_nat m]
      have hrew : (fun n => (H m (n + m) : X → ℂ) x) = fun k => (opProd (fun j => (Am j).op) k f : X → ℂ) x := by
        funext k; rw [add_comm, hPm_eq]
      rw [hrew]; exact hx
    refine ⟨g, hae_H, hl2_H, ?_, ?_⟩
    · intro r hr
      have hvar_r := hvar r hr
      have hconst : (4 * M.C_lep / (1 / 2 : ℝ)) * Real.sqrt (r / (r - 2)) * ‖f‖ =
          8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖ := by ring
      rw [hconst] at hvar_r
      have heq_r : ∀ x, rVariationOn r (fun n => (H m n : X → ℂ) x) {n | m ≤ n} =
          rVariation r (fun k => (opProd (fun j => (Am j).op) k f : X → ℂ) x) := by
        intro x
        rw [rVariationOn_Ici_eq]
        simp_rw [hPm_eq]
      simp_rw [heq_r]
      exact hvar_r
    · have hconst : (16 / (1 / 2 : ℝ)) * ‖f‖ = 32 * ‖f‖ := by ring
      rw [hconst] at hjmp
      unfold jumpSeminorm2On
      refine iSup₂_le fun lam hlam => ?_
      have heq_j : (fun x => ((jumpCountOn (fun n => (H m n : X → ℂ) x) {n | m ≤ n} lam : ℕ∞) : ℝ≥0∞)) =
          (fun x => ((jumpCountOn (fun k => (opProd (fun j => (Am j).op) k f : X → ℂ) x) Set.univ lam : ℕ∞) : ℝ≥0∞)) := by
        ext x
        rw [jumpCountOn_Ici_eq]
        simp_rw [hPm_eq]
      rw [heq_j]
      exact le_trans (le_iSup₂_of_le lam hlam le_rfl) hjmp
  choose Hinf hHinf_ae hHinf_l2 hHinf_var hHinf_jmp using hshift_data
  -- Norm bound: ‖Hinf K‖ ≤ ‖f‖
  have hH_norm : ∀ m n, ‖H m n‖ ≤ ‖f‖ := by
    intro m n
    have hop_le : ∀ (B : ℕ → L2Space X ν →L[ℂ] L2Space X ν) (k : ℕ),
        (∀ j, ‖B j‖ ≤ 1) → ‖opProd B k‖ ≤ 1 := by
      intro B k hB
      induction k with
      | zero => exact ContinuousLinearMap.norm_id_le
      | succ k ih =>
        rw [opProd]
        calc ‖opProd B k * B k‖ ≤ ‖opProd B k‖ * ‖B k‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * 1 := mul_le_mul ih (hB k) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    calc ‖H m n‖ ≤ ‖tailProd (fun s => (A s).op) m n‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (hop_le _ _ fun j => (A _).op_norm_le) (norm_nonneg f)
      _ = ‖f‖ := one_mul _
  have hHinf_norm : ∀ K, ‖Hinf K‖ ≤ ‖f‖ := fun K =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hHinf_l2 K))
      (Eventually.of_forall fun n => hH_norm K n)
  -- Key identity: for m ≤ K, Hinf m = tailProd A m K (Hinf K)
  have hHinf_factor : ∀ {m K : ℕ}, m ≤ K → Hinf m = tailProd (fun s => (A s).op) m K (Hinf K) := by
    intro m K hmK
    have ht1 : Tendsto (fun n => H m (n + K)) atTop (𝓝 (Hinf m)) :=
      (hHinf_l2 m).comp (tendsto_add_atTop_nat K)
    have ht2 : Tendsto (fun n => tailProd (fun s => (A s).op) m K (H K (n + K))) atTop
        (𝓝 (tailProd (fun s => (A s).op) m K (Hinf K))) :=
      ((tailProd (fun s => (A s).op) m K).continuous.tendsto (Hinf K)).comp
        ((hHinf_l2 K).comp (tendsto_add_atTop_nat K))
    have heq : (fun n => H m (n + K)) = fun n => tailProd (fun s => (A s).op) m K (H K (n + K)) := by
      funext n
      change tailProd (fun s => (A s).op) m (n + K) f =
        (tailProd (fun s => (A s).op) m K * tailProd (fun s => (A s).op) K (n + K)) f
      rw [tailProd_mul _ hcomm hmK (Nat.le_add_left K n)]
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  -- Step 2: Finite-horizon bounds on Hinf 0, ..., Hinf K via time-reversal
  have hHinf_fin_bounds : ∀ K : ℕ,
      ((∫⁻ x, (⨆ m : Fin (K + 1), ENNReal.ofReal ‖(Hinf m.1 : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (25 * ‖f‖)) ∧
      (∀ r : ℝ, 2 < r →
        (∫⁻ x, (rVariationFin r (fun m => (Hinf m : X → ℂ) x) K) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖)) ∧
      (jumpSeminorm2On ν (fun m x => (Hinf m : X → ℂ) x) (Set.Iic K)
        ≤ ENNReal.ofReal (32 * ‖f‖)) := by
    intro K
    let BK : ℕ → MarkovOp ν := fun l => if l < K then A (K - 1 - l) else A 0
    have hBK_comm : ∀ i j, (BK i).op * (BK j).op = (BK j).op * (BK i).op := by
      intro i j; dsimp only [BK]; split_ifs <;> exact hcomm _ _
    have hBK_spec : ∀ j, SpectrumInIcc (BK j).op (1 / 2) := by
      intro j; dsimp only [BK]; split_ifs <;> exact hspec _
    obtain ⟨hmaxK, hvarK, _, _⟩ := ct_theorem_1 R M BK hδ0 hδ1 hBK_comm hBK_spec (Hinf K)
    have hjmpK := ct_theorem_7_reversible R BK hδ0 hδ1 hBK_comm hBK_spec (Hinf K)
    let QK : ℕ → L2Space X ν := fun j => opProd (fun l => (BK l).op) j (Hinf K)
    have hQK_eq : ∀ j ≤ K, QK j = Hinf (K - j) := by
      intro j hj
      dsimp only [QK]
      have hop : opProd (fun l => (BK l).op) j = tailProd (fun s => (A s).op) (K - j) K := by
        have hfun : (fun l => (BK l).op) = (fun l => if l < K then (A (K - 1 - l)).op else (A 0).op) := by
          ext l; dsimp only [BK]; split_ifs <;> rfl
        rw [hfun]
        exact opProd_rev_eq_tailProd (fun s => (A s).op) hcomm K j hj
      rw [hop, ← hHinf_factor (Nat.sub_le K j)]
    refine ⟨?_, ?_, ?_⟩
    · have hmax_le :
          (∫⁻ x, (⨆ m : Fin (K + 1), ENNReal.ofReal ‖(Hinf m.1 : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
          (∫⁻ x, (⨆ j : ℕ, ENNReal.ofReal ‖(QK j : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)) (by norm_num)
        refine iSup_le fun m => ?_
        have hmj : Hinf m.1 = QK (K - m.1) := by
          rw [hQK_eq (K - m.1) (Nat.sub_le K m.1)]
          congr 1; omega
        rw [hmj]
        exact le_iSup (fun j : ℕ => ENNReal.ofReal ‖(QK j : X → ℂ) x‖) (K - m.1)
      refine hmax_le.trans (hmaxK.trans (ENNReal.ofReal_le_ofReal ?_))
      have := hHinf_norm K
      linarith
    · intro r hr
      have hvar_r := hvarK r hr
      have hle :
          (∫⁻ x, (rVariationFin r (fun m => (Hinf m : X → ℂ) x) K) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
          (∫⁻ x, (rVariation r (fun j => (QK j : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)) (by norm_num)
        rw [rVariationFin_rev r (fun m => (Hinf m : X → ℂ) x) K]
        have hcongr : rVariationFin r (fun j => (Hinf (K - j) : X → ℂ) x) K =
            rVariationFin r (fun j => (QK j : X → ℂ) x) K :=
          rVariationOn_congr r fun j hj => by rw [hQK_eq j hj]
        rw [hcongr, rVariation_eq_iSup_rVariationFin]
        exact le_iSup (fun N => rVariationFin r (fun j => (QK j : X → ℂ) x) N) K
      refine hle.trans (hvar_r.trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 : (4 * M.C_lep / (1 / 2 : ℝ)) * Real.sqrt (r / (r - 2)) * ‖Hinf K‖ ≤
          8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖ := by
        have hC : 0 ≤ 8 * M.C_lep * Real.sqrt (r / (r - 2)) :=
          mul_nonneg (mul_nonneg (by norm_num) M.hC_lep.le) (Real.sqrt_nonneg _)
        have := hHinf_norm K
        calc (4 * M.C_lep / (1 / 2 : ℝ)) * Real.sqrt (r / (r - 2)) * ‖Hinf K‖
            = 8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖Hinf K‖ := by ring
          _ ≤ 8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖ := by gcongr
      exact h1
    · unfold jumpSeminorm2On
      refine iSup₂_le fun lam hlam => ?_
      have hle :
          ENNReal.ofReal lam *
            (∫⁻ x, ((jumpCountOn (fun m => (Hinf m : X → ℂ) x) (Set.Iic K) lam : ℕ∞) : ℝ≥0∞) ∂ν) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal lam *
            (∫⁻ x, ((jumpCountOn (fun j => (QK j : X → ℂ) x) Set.univ lam : ℕ∞) : ℝ≥0∞) ∂ν) ^ (1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)) zero_le
        rw [jumpCountOn_rev_Iic' (fun m => (Hinf m : X → ℂ) x) K lam]
        rw [jumpCountOn_congr_Iic (v := fun j => (QK j : X → ℂ) x) (fun j hj => by rw [hQK_eq j hj]) lam]
        refine enat_cast_mono (iSup₂_le fun l ⟨c⟩ => le_iSup₂_of_le l ⟨{
          left := c.left
          right := c.right
          left_mem := fun _ => Set.mem_univ _
          right_mem := fun _ => Set.mem_univ _
          lt_pair := c.lt_pair
          ordered := c.ordered
          large := c.large
        }⟩ le_rfl)
      refine hle.trans ((le_trans (le_iSup₂_of_le lam hlam le_rfl) hjmpK).trans (ENNReal.ofReal_le_ofReal ?_))
      have := hHinf_norm K
      linarith
  -- Step 3: Pass K → ∞ for Hinf maximal, r-variation, and jump bounds
  have hHinf_max :
      (∫⁻ x, (⨆ m : ℕ, ENNReal.ofReal ‖(Hinf m : X → ℂ) x‖) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (25 * ‖f‖) := by
    exact lintegral_iSup_nat_rpow_two_le (fun m x => ENNReal.ofReal ‖(Hinf m : X → ℂ) x‖)
      (fun m => ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (Hinf m)).norm.aemeasurable)
      (ENNReal.ofReal (25 * ‖f‖))
      (fun K => (hHinf_fin_bounds K).1)
  have hHinf_rvar : ∀ r : ℝ, 2 < r →
      (∫⁻ x, (rVariation r (fun m => (Hinf m : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖) := by
    intro r hr
    have hcount : ∀ (N l : ℕ), Countable (IncChain (Set.Iic N) l) := fun N l =>
      Function.Injective.countable (f := fun c : IncChain (Set.Iic N) l => c.idx)
        (fun c1 c2 h => by cases c1; cases c2; simpa using h)
    have ham_fin : ∀ K : ℕ, AEMeasurable (fun x => (rVariationFin r (fun m => (Hinf m : X → ℂ) x) K) ^ (2 : ℝ)) ν := by
      intro K
      refine AEMeasurable.pow_const ?_ 2
      unfold rVariationFin rVariationOn
      refine AEMeasurable.iSup fun l => ?_
      have := hcount K l
      refine AEMeasurable.iSup fun ch => ?_
      refine ENNReal.continuous_ofReal.measurable.comp_aemeasurable ?_
      refine AEMeasurable.pow_const ?_ _
      have hterm : ∀ j : Fin l, AEMeasurable
          (fun x => ‖(Hinf (ch.idx j.succ) : X → ℂ) x - (Hinf (ch.idx j.castSucc) : X → ℂ) x‖ ^ r) ν := fun j =>
        ((Lp.aestronglyMeasurable (Hinf (ch.idx j.succ))).sub
          (Lp.aestronglyMeasurable (Hinf (ch.idx j.castSucc)))).norm.aemeasurable.pow_const r
      exact Finset.aemeasurable_fun_sum Finset.univ fun j _ => hterm j
    have hmono : ∀ᵐ x ∂ν, Monotone (fun K => (rVariationFin r (fun m => (Hinf m : X → ℂ) x) K) ^ (2 : ℝ)) :=
      Eventually.of_forall fun x K1 K2 hle =>
        ENNReal.rpow_le_rpow (rVariationFin_mono r _ hle) (by norm_num)
    have hlin : ∫⁻ x, (rVariation r (fun m => (Hinf m : X → ℂ) x)) ^ (2 : ℝ) ∂ν ≤
        (ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖)) ^ (2 : ℝ) := by
      have heq : (fun x => (rVariation r (fun m => (Hinf m : X → ℂ) x)) ^ (2 : ℝ)) =
          fun x => ⨆ K : ℕ, (rVariationFin r (fun m => (Hinf m : X → ℂ) x) K) ^ (2 : ℝ) := by
        ext x
        rw [rVariation_eq_iSup_rVariationFin, iSup_rpow_two]
      rw [heq, lintegral_iSup' ham_fin hmono]
      refine iSup_le fun K => ?_
      have hK := ENNReal.rpow_le_rpow ((hHinf_fin_bounds K).2.1 r hr) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hK
    calc (∫⁻ x, (rVariation r (fun m => (Hinf m : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ((ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlin (by norm_num)
      _ = ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖) := by
          rw [← ENNReal.rpow_mul]; norm_num
  have hHinf_jmp_inf : jumpSeminorm2 ν (fun m x => (Hinf m : X → ℂ) x) ≤ ENNReal.ofReal (32 * ‖f‖) := by
    let H_mk : ℕ → X → ℂ := fun m => (Lp.aestronglyMeasurable (Hinf m)).mk (Hinf m)
    have hH_mk_meas : ∀ m, Measurable (H_mk m) := fun m =>
      (Lp.aestronglyMeasurable (Hinf m)).stronglyMeasurable_mk.measurable
    have hH_all_ae : ∀ᵐ x ∂ν, ∀ m : ℕ, (Hinf m : X → ℂ) x = H_mk m x :=
      ae_all_iff.mpr fun m => (Lp.aestronglyMeasurable (Hinf m)).ae_eq_mk
    unfold jumpSeminorm2 jumpSeminorm2On
    refine iSup₂_le fun lam hlam => ?_
    have hcongr_u :
        ∫⁻ x, ((jumpCountOn (fun m => (Hinf m : X → ℂ) x) Set.univ lam : ℕ∞) : ℝ≥0∞) ∂ν =
        ∫⁻ x, ((jumpCountOn (fun m => H_mk m x) Set.univ lam : ℕ∞) : ℝ≥0∞) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hH_all_ae] with x hx
      have hfun : (fun m => (Hinf m : X → ℂ) x) = (fun m => H_mk m x) := funext hx
      rw [hfun]
    rw [hcongr_u]
    let g : ℕ → X → ℝ≥0∞ := fun K x =>
      ((jumpCountOn (fun m => H_mk m x) (Set.Iic K) lam : ℕ∞) : ℝ≥0∞)
    have hg_meas : ∀ K, Measurable (g K) := by
      intro K
      -- Express jumpCountOn as iSup over countable Finset-indexed valid chains
      have hcount : ∀ l : ℕ, Countable (JumpChain (fun _ : ℕ => (0 : ℂ)) (Set.Iic K) 0 l) := by
        intro l
        refine Function.Injective.countable
          (f := fun c : JumpChain (fun _ : ℕ => (0 : ℂ)) (Set.Iic K) 0 l => (c.left, c.right)) ?_
        intro c1 c2 h
        cases c1; cases c2; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      -- Better: write g K x = ⨆ (l ≤ K) (lr : (Fin l → Fin (K+1)) × (Fin l → Fin (K+1))), indicator
      let good (l : ℕ) (left right : Fin l → Fin (K + 1)) (x : X) : Prop :=
        (∀ j, (left j).1 < (right j).1) ∧
        (∀ (j : Fin l) (hj : j.1 + 1 < l), (right j).1 ≤ (left ⟨j.1 + 1, hj⟩).1) ∧
        (∀ j, lam < ‖H_mk (right j).1 x - H_mk (left j).1 x‖)
      have hgood_meas : ∀ l left right, MeasurableSet {x : X | good l left right x} := by
        intro l left right
        change MeasurableSet ({x : X | ∀ j, (left j).1 < (right j).1} ∩
          ({x : X | ∀ (j : Fin l) (hj : j.1 + 1 < l), (right j).1 ≤ (left ⟨j.1 + 1, hj⟩).1} ∩
            {x : X | ∀ j : Fin l, lam < ‖H_mk (right j).1 x - H_mk (left j).1 x‖}))
        refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter (MeasurableSet.const _) ?_)
        have hset : {x : X | ∀ j : Fin l, lam < ‖H_mk (right j).1 x - H_mk (left j).1 x‖} =
            ⋂ j : Fin l, {x : X | lam < ‖H_mk (right j).1 x - H_mk (left j).1 x‖} := by
          ext x; simp
        rw [hset]
        refine MeasurableSet.iInter fun j => ?_
        exact measurableSet_lt measurable_const ((hH_mk_meas _).sub (hH_mk_meas _)).norm
      have hg_eq : g K = fun x => ⨆ (l : ℕ) (left : Fin l → Fin (K + 1)) (right : Fin l → Fin (K + 1)),
          Set.indicator {x : X | good l left right x} (fun _ => (l : ℝ≥0∞)) x := by
        ext x
        apply le_antisymm
        · dsimp only [g, jumpCountOn]
          have h1 : ((⨆ (m : ℕ) (_ : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m)), (m : ℕ∞) : ℕ∞) : ℝ≥0∞) =
              ⨆ (m : ℕ) (_ : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m)), (m : ℝ≥0∞) := by
            apply le_antisymm
            · have hleK : (⨆ (m : ℕ) (_ : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m)), (m : ℕ∞)) ≤ ((K + 1 : ℕ) : ℕ∞) := by
                refine iSup₂_le fun m ⟨c⟩ => ?_
                have hstep : ∀ (b : ℕ) (hb : b < m) (a : ℕ) (ha : a < m), a < b → c.right ⟨a, ha⟩ < c.right ⟨b, hb⟩ := by
                  intro b; induction b with
                  | zero => intro _ _ _ hab; omega
                  | succ b ih =>
                    intro hb a ha hab
                    by_cases hEq : a = b
                    · subst hEq
                      have hord : c.right ⟨a, ha⟩ ≤ c.left ⟨a + 1, hb⟩ := c.ordered ⟨a, ha⟩ hb
                      have hltp : c.left ⟨a + 1, hb⟩ < c.right ⟨a + 1, hb⟩ := c.lt_pair ⟨a + 1, hb⟩
                      omega
                    · have h1 := ih (by omega) a ha (by omega)
                      have hord : c.right ⟨b, by omega⟩ ≤ c.left ⟨b + 1, hb⟩ := c.ordered ⟨b, by omega⟩ hb
                      have hltp : c.left ⟨b + 1, hb⟩ < c.right ⟨b + 1, hb⟩ := c.lt_pair ⟨b + 1, hb⟩
                      omega
                have hinj : Function.Injective c.right := by
                  intro i j hij
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have hlt' := hstep j.1 j.2 i.1 i.2 hlt
                    simp only [Fin.eta] at hlt'
                    omega
                  · have hgt' := hstep i.1 i.2 j.1 j.2 hgt
                    simp only [Fin.eta] at hgt'
                    omega
                have hcard := Fintype.card_le_of_injective
                  (fun j : Fin m => (⟨c.right j, Nat.lt_succ_of_le (c.right_mem j)⟩ : Fin (K + 1)))
                  (fun i j h => hinj (by simpa [Fin.ext_iff] using h))
                have hmle : m ≤ K + 1 := by simpa using hcard
                exact_mod_cast hmle
              cases hval : (⨆ (m : ℕ) (_ : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m)), (m : ℕ∞)) with
              | top =>
                rw [hval] at hleK
                exact absurd hleK (not_le_of_gt (WithTop.coe_lt_top (K + 1)))
              | coe k =>
                by_cases hk0 : k = 0
                · subst hk0; simp
                · have hex : ∃ m : ℕ, k ≤ m ∧ Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m) := by
                    by_contra hno
                    have hle : (⨆ (m : ℕ) (_ : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m)), (m : ℕ∞)) ≤ ((k - 1 : ℕ) : ℕ∞) := by
                      refine iSup₂_le fun m hm => ?_
                      have : m < k := lt_of_not_ge fun hkm => hno ⟨m, hkm, hm⟩
                      exact_mod_cast Nat.le_sub_one_of_lt this
                    rw [hval] at hle
                    have : k ≤ k - 1 := by exact_mod_cast hle
                    omega
                  rcases hex with ⟨m, hkm, hm⟩
                  have hkm' : (k : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hkm
                  exact le_trans hkm' (le_iSup_of_le m (le_iSup_of_le hm le_rfl))
            · refine iSup₂_le fun m hm => ?_
              have hle : (m : ℕ∞) ≤ ⨆ (n : ℕ) (_ : Nonempty (JumpChain (fun k => H_mk k x) (Set.Iic K) lam n)), (n : ℕ∞) :=
                le_iSup₂_of_le m hm le_rfl
              exact enat_cast_mono hle
          rw [h1]
          refine iSup₂_le fun l ⟨c⟩ => ?_
          let left : Fin l → Fin (K + 1) := fun j => ⟨c.left j, Nat.lt_succ_of_le (c.left_mem j)⟩
          let right : Fin l → Fin (K + 1) := fun j => ⟨c.right j, Nat.lt_succ_of_le (c.right_mem j)⟩
          have hgx : x ∈ {y : X | good l left right y} := ⟨c.lt_pair, c.ordered, c.large⟩
          refine le_trans ?_ (le_iSup_of_le l (le_iSup_of_le left (le_iSup_of_le right le_rfl)))
          rw [Set.indicator_of_mem hgx]
        · refine iSup_le fun l => iSup_le fun left => iSup_le fun right => ?_
          by_cases hgx : x ∈ {y : X | good l left right y}
          · rw [Set.indicator_of_mem hgx]
            have hne : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam l) := ⟨{
              left := fun j => (left j).1
              right := fun j => (right j).1
              left_mem := fun j => Nat.le_of_lt_succ (left j).2
              right_mem := fun j => Nat.le_of_lt_succ (right j).2
              lt_pair := hgx.1
              ordered := hgx.2.1
              large := hgx.2.2
            }⟩
            have hle : (l : ℕ∞) ≤ jumpCountOn (fun n => H_mk n x) (Set.Iic K) lam :=
              le_iSup₂_of_le l hne le_rfl
            exact enat_cast_mono hle
          · rw [Set.indicator_of_notMem hgx]; exact zero_le
      rw [hg_eq]
      exact Measurable.iSup fun l => Measurable.iSup fun left => Measurable.iSup fun right =>
        measurable_const.indicator (hgood_meas l left right)
    have hg_mono : Monotone g := fun K1 K2 hle x => by
      refine enat_cast_mono (iSup₂_le fun m ⟨c⟩ => le_iSup₂_of_le m ⟨{
        left := c.left
        right := c.right
        left_mem := fun j => le_trans (c.left_mem j) hle
        right_mem := fun j => le_trans (c.right_mem j) hle
        lt_pair := c.lt_pair
        ordered := c.ordered
        large := c.large
      }⟩ le_rfl)
    have hg_iSup :
        (fun x => ((jumpCountOn (fun m => H_mk m x) Set.univ lam : ℕ∞) : ℝ≥0∞)) =
        fun x => ⨆ K : ℕ, g K x := by
      ext x
      apply le_antisymm
      · cases htop : jumpCountOn (fun m => H_mk m x) Set.univ lam with
        | top =>
          by_contra hlt
          push_neg at hlt
          obtain ⟨k, hk⟩ := exists_nat_gt (⨆ K : ℕ, g K x).toReal
          have hk_gt : (⨆ K : ℕ, g K x) < (k : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal (lt_top_iff_ne_top.mp (lt_of_lt_of_le hlt le_top)),
              ← ENNReal.ofReal_natCast]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hk)).mpr hk
          have hex : ∃ m : ℕ, k ≤ m ∧ Nonempty (JumpChain (fun n => H_mk n x) Set.univ lam m) := by
            by_contra hno
            have hle : jumpCountOn (fun n => H_mk n x) Set.univ lam ≤ (k : ℕ∞) := by
              refine iSup₂_le fun m hm => ?_
              exact_mod_cast le_of_lt (lt_of_not_ge fun hkm => hno ⟨m, hkm, hm⟩)
            rw [htop] at hle; simp at hle
          rcases hex with ⟨m, hkm, ⟨c⟩⟩
          let K : ℕ := Finset.univ.sup c.right
          have hneK : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m) := ⟨{
            left := c.left
            right := c.right
            left_mem := fun j => le_trans (le_of_lt (c.lt_pair j)) (Finset.le_sup (f := c.right) (Finset.mem_univ j))
            right_mem := fun j => Finset.le_sup (f := c.right) (Finset.mem_univ j)
            lt_pair := c.lt_pair
            ordered := c.ordered
            large := c.large
          }⟩
          have hleK : (k : ℝ≥0∞) ≤ g K x :=
            le_trans (by exact_mod_cast hkm) (enat_cast_mono (le_iSup₂_of_le m hneK le_rfl))
          exact not_lt_of_ge (le_trans hleK (le_iSup (fun K => g K x) K)) hk_gt
        | coe k =>
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hex : ∃ m : ℕ, k ≤ m ∧ Nonempty (JumpChain (fun n => H_mk n x) Set.univ lam m) := by
              by_contra hno
              have hle : jumpCountOn (fun n => H_mk n x) Set.univ lam ≤ ((k - 1 : ℕ) : ℕ∞) := by
                refine iSup₂_le fun m hm => ?_
                have : m < k := lt_of_not_ge fun hkm => hno ⟨m, hkm, hm⟩
                exact_mod_cast Nat.le_sub_one_of_lt this
              rw [htop] at hle
              have : k ≤ k - 1 := by exact_mod_cast hle
              omega
            rcases hex with ⟨m, hkm, ⟨c⟩⟩
            let K : ℕ := Finset.univ.sup c.right
            have hneK : Nonempty (JumpChain (fun n => H_mk n x) (Set.Iic K) lam m) := ⟨{
              left := c.left
              right := c.right
              left_mem := fun j => le_trans (le_of_lt (c.lt_pair j)) (Finset.le_sup (f := c.right) (Finset.mem_univ j))
              right_mem := fun j => Finset.le_sup (f := c.right) (Finset.mem_univ j)
              lt_pair := c.lt_pair
              ordered := c.ordered
              large := c.large
            }⟩
            exact le_trans (by exact_mod_cast hkm)
              (le_trans (enat_cast_mono (le_iSup₂_of_le m hneK le_rfl)) (le_iSup (fun K => g K x) K))
      · refine iSup_le fun K => enat_cast_mono (iSup₂_le fun m ⟨c⟩ => le_iSup₂_of_le m ⟨{
          left := c.left
          right := c.right
          left_mem := fun _ => Set.mem_univ _
          right_mem := fun _ => Set.mem_univ _
          lt_pair := c.lt_pair
          ordered := c.ordered
          large := c.large
        }⟩ le_rfl)
    rw [hg_iSup, lintegral_iSup hg_meas hg_mono]
    have hbound_K : ∀ K : ℕ, ∫⁻ x, g K x ∂ν ≤ (ENNReal.ofReal (32 * ‖f‖ / lam)) ^ (2 : ℝ) := by
      intro K
      have hcongr_K : ∫⁻ x, g K x ∂ν =
          ∫⁻ x, ((jumpCountOn (fun m => (Hinf m : X → ℂ) x) (Set.Iic K) lam : ℕ∞) : ℝ≥0∞) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hH_all_ae] with x hx
        have hfun : (fun m => (Hinf m : X → ℂ) x) = (fun m => H_mk m x) := funext hx
        simp [g, hfun]
      rw [hcongr_K]
      have hK := le_trans (le_iSup₂_of_le lam hlam le_rfl) (hHinf_fin_bounds K).2.2
      have hlam_pos : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
      have hlam_top : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
      have hhalf :
          (∫⁻ x, ((jumpCountOn (fun m => (Hinf m : X → ℂ) x) (Set.Iic K) lam : ℕ∞) : ℝ≥0∞) ∂ν) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (32 * ‖f‖ / lam) := by
        rw [ENNReal.ofReal_div_of_pos hlam,
          ENNReal.le_div_iff_mul_le (Or.inl hlam_pos) (Or.inl hlam_top), mul_comm]
        exact hK
      have hsq := ENNReal.rpow_le_rpow hhalf (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hsq
    have hsup_le : (⨆ K : ℕ, ∫⁻ x, g K x ∂ν) ≤ (ENNReal.ofReal (32 * ‖f‖ / lam)) ^ (2 : ℝ) :=
      iSup_le hbound_K
    calc ENNReal.ofReal lam * (⨆ K : ℕ, ∫⁻ x, g K x ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal lam * ((ENNReal.ofReal (32 * ‖f‖ / lam)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal lam * ENNReal.ofReal (32 * ‖f‖ / lam) := by rw [← ENNReal.rpow_mul]; norm_num
      _ = ENNReal.ofReal (lam * (32 * ‖f‖ / lam)) := (ENNReal.ofReal_mul hlam.le).symm
      _ = ENNReal.ofReal (32 * ‖f‖) := by congr 1; field_simp
  -- Step 4: Convergence of Hinf via ae_l2_conv_of_max_rvar
  obtain ⟨hHinf_conv_ae, hHinf_conv_l2⟩ :=
    ae_l2_conv_of_max_rvar Hinf hHinf_max (hHinf_rvar 3 (by norm_num))
  -- Step 5: Assemble all conclusions
  refine ⟨Hinf, fun m => ⟨hHinf_ae m, hHinf_l2 m⟩, hHinf_conv_ae, hHinf_conv_l2, ?_, ?_⟩
  · intro r hr
    have h1 : (⨆ m : ℕ, (∫⁻ x, (rVariationOn r (fun n => (H m n : X → ℂ) x) {n | m ≤ n}) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖) := iSup_le fun m => hHinf_var m r hr
    have h2 := hHinf_rvar r hr
    have hnn : 0 ≤ 8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) M.hC_lep.le) (Real.sqrt_nonneg _)) (norm_nonneg f)
    calc (⨆ m : ℕ, (∫⁻ x, (rVariationOn r (fun n => (H m n : X → ℂ) x) {n | m ≤ n}) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) +
          (∫⁻ x, (rVariation r (fun m => (Hinf m : X → ℂ) x)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖) +
          ENNReal.ofReal (8 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖) := add_le_add h1 h2
      _ = ENNReal.ofReal (16 * M.C_lep * Real.sqrt (r / (r - 2)) * ‖f‖) := by
          rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring
  · have h1 : (⨆ m : ℕ, jumpSeminorm2On ν (fun n x => (H m n : X → ℂ) x) {n | m ≤ n}) ≤
        ENNReal.ofReal (32 * ‖f‖) := iSup_le hHinf_jmp
    have hnn : 0 ≤ 32 * ‖f‖ := by positivity
    calc (⨆ m : ℕ, jumpSeminorm2On ν (fun n x => (H m n : X → ℂ) x) {n | m ≤ n}) +
          jumpSeminorm2 ν (fun m x => (Hinf m : X → ℂ) x)
        ≤ ENNReal.ofReal (32 * ‖f‖) + ENNReal.ofReal (32 * ‖f‖) := add_le_add h1 hHinf_jmp_inf
      _ = ENNReal.ofReal (64 * ‖f‖) := by
          rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

/-- **Telescoping recurrence (`CT:Theorem 5`, `L7251-L7255`):**
For any sequence of operators `B_s` and vectors `F_{m,n}` satisfying `F_{m,m} = F` and
error `R_{m,s} = F_{m,s+1} - B_s F_{m,s}`, we have the exact identity
`F_{m,n} = H_{m,n} F + ∑_{s=m}^{n-1} H_{s+1,n} R_{m,s}` for all `m ≤ n`. -/
theorem ct_theorem_5_recurrence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : ℕ → H →L[ℂ] H)
    (hcomm : ∀ i j, B i * B j = B j * B i)
    (F : ℕ → ℕ → H) (m n : ℕ) (hmn : m ≤ n) :
    F m n =
      tailProd B m n (F m m) +
      ∑ s ∈ Finset.Ico m n, tailProd B (s + 1) n (F m (s + 1) - B s (F m s)) := by
  have hmul : ∀ k l, k ≤ l → B l * tailProd B k l = tailProd B k (l + 1) := by
    intro k l hkl
    have hsub : l + 1 - k = (l - k) + 1 := by omega
    unfold tailProd
    rw [hsub, opProd]
    have hkl_eq : k + (l - k) = l := by omega
    rw [hkl_eq]
    -- Show B l commutes with opProd (fun j => B (k + j)) (l - k)
    have hcomm_prod : ∀ r : ℕ, B l * opProd (fun j => B (k + j)) r =
        opProd (fun j => B (k + j)) r * B l := by
      intro r
      induction r with
      | zero => simp [opProd]
      | succ r ih =>
        simp only [opProd]
        rw [← mul_assoc, ih, mul_assoc, hcomm l (k + r), ← mul_assoc]
    exact hcomm_prod (l - k)
  induction n, hmn using Nat.le_induction with
  | base =>
    simp [tailProd, opProd]
  | succ n hmn ih =>
    have hstep : F m (n + 1) = B n (F m n) + (F m (n + 1) - B n (F m n)) := by abel
    rw [hstep]
    nth_rw 1 [ih]
    rw [map_add, map_sum]
    have h1 : B n (tailProd B m n (F m m)) = tailProd B m (n + 1) (F m m) := by
      change (B n * tailProd B m n) (F m m) = tailProd B m (n + 1) (F m m)
      rw [hmul m n hmn]
    have h2 : ∑ s ∈ Finset.Ico m n, B n (tailProd B (s + 1) n (F m (s + 1) - B s (F m s))) =
        ∑ s ∈ Finset.Ico m n, tailProd B (s + 1) (n + 1) (F m (s + 1) - B s (F m s)) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : s + 1 ≤ n := (Finset.mem_Ico.mp hs).2
      change (B n * tailProd B (s + 1) n) (F m (s + 1) - B s (F m s)) = _
      rw [hmul (s + 1) n hs1]
    rw [h1, h2, Finset.sum_Ico_succ_top hmn]
    have hself : tailProd B (n + 1) (n + 1) = 1 := by simp [tailProd, opProd]
    rw [hself]
    change tailProd B m (n + 1) (F m m) +
        ∑ x ∈ Finset.Ico m n, tailProd B (x + 1) (n + 1) (F m (x + 1) - B x (F m x)) +
        (F m (n + 1) - B n (F m n)) =
      tailProd B m (n + 1) (F m m) +
        (∑ x ∈ Finset.Ico m n, tailProd B (x + 1) (n + 1) (F m (x + 1) - B x (F m x)) +
          (F m (n + 1) - B n (F m n)))
    exact add_assoc _ _ _

end

end JumpsMultipleErgodic.MarkovDigits
