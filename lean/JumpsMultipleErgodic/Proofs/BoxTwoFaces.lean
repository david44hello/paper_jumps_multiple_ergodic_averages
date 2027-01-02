-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.BoxNorm
public import JumpsMultipleErgodic.Defs.Markov
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Section 8.7 (`BE:Theorem 6` = `BE:thm:twobox`) and Intro Theorem 4 (`thm:introbox`)

Self-contained proof (ZERO external axioms!) of:
- Two-faces Cauchy–Schwarz inequality on `Fin r` (`BE:eq:twofaces`)
- Nonnegativity of `gammaBoxPow` and identification with the integrated finite cube box power
- Convolved-time `L^2` bound `‖b_r^{*(k+1)} avg‖_2 ≤ Γ_{1,r} * Γ_{2,r}` (`BE:eq:convolvedbox`)
- Sharp-interval polynomial decomposition `b_L = b_L^{k+1} + ∑_{r < L dyadic} (r/L) b_r^{k+1} (1 - z^L) P(z^r)`
- Quantitative dyadic quadratic variation bound `BE:Theorem 6` (on base `Y = X`)
- Headline Introduction Theorem 4 (`thm:introbox`): summability of `∑_{m=0}^∞ Γ_{1,2^m}^2 Γ_{2,2^m}^2 < ∞`
  implies almost everywhere convergence to `0` and almost everywhere finite quadratic variation.
-/

namespace JumpsMultipleErgodic.BoxTwoFaces

open MeasureTheory Finset Filter Topology JumpsMultipleErgodic.BoxNorm
open scoped ENNReal NNReal

noncomputable section

/-! ### Helper lemmas for `conjIf`, `autoPow`, `shiftEquiv`, and finite Cauchy–Schwarz -/

def conjIf (b : Bool) (z : ℂ) : ℂ := if b then star z else z

lemma conjIf_false (z : ℂ) : conjIf false z = z := rfl
lemma conjIf_true (z : ℂ) : conjIf true z = star z := rfl

lemma conjIf_mul (b : Bool) (z w : ℂ) : conjIf b (z * w) = conjIf b z * conjIf b w := by
  cases b <;> simp [conjIf]

lemma conjIf_prod {ι : Type*} (s : Finset ι) (b : Bool) (f : ι → ℂ) :
    conjIf b (∏ i ∈ s, f i) = ∏ i ∈ s, conjIf b (f i) := by
  cases b <;> simp [conjIf]

lemma star_conjIf (b : Bool) (z : ℂ) : star (conjIf b z) = conjIf (!b) z := by
  cases b <;> simp [conjIf]

lemma norm_conjIf (b : Bool) (z : ℂ) : ‖conjIf b z‖ = ‖z‖ := by
  cases b <;> simp [conjIf]

/-- Cauchy–Schwarz on a finite type `ι` with complex values:
`‖∑ i, f i * g i‖ ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) * (∑ i, ‖g i‖ ^ 2)`. -/
lemma finset_cauchy_schwarz_complex {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * (∑ i ∈ s, ‖g i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, f i * g i‖ ≤ ∑ i ∈ s, ‖f i‖ * ‖g i‖ :=
    (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul])
  have h2 : (∑ i ∈ s, ‖f i‖ * ‖g i‖) ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * (∑ i ∈ s, ‖g i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Norm squared of a finite sum of complex numbers equals the double sum of `f i * star (f j)`. -/
lemma norm_sum_sq_eq_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = RCLike.re (∑ i ∈ s, ∑ j ∈ s, f i * star (f j)) := by
  have h1 : ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) = (∑ i ∈ s, f i) * star (∑ j ∈ s, f j) := by
    rw [RCLike.star_def, Complex.ofReal_pow, Complex.mul_conj']
  rw [star_sum, Finset.sum_mul_sum] at h1
  have hre := congrArg RCLike.re h1
  rw [RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
  simpa [RCLike.re_eq_complex_re, Finset.sum_product] using hre

private lemma prod_le_one_of_le_one {ι : Type*} (s : Finset ι) (φ : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ φ i) (h1 : ∀ i ∈ s, φ i ≤ 1) :
    ∏ i ∈ s, φ i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, φ i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, φ i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma norm_sum_sq_eq_double_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, f i * star (f j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- Parity of `card (filter (fun j => ω j) univ)` modulo 2 as a `Bool`. -/
def boolParity {k : ℕ} (ω : Fin k → Bool) : Bool :=
  decide ((Finset.univ.filter (fun j : Fin k => ω j = true)).card % 2 = 1)

lemma conjIf_boolParity_eq {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    (if (Finset.univ.filter (fun j => ω j)).card % 2 = 0 then z else star z) =
      conjIf (boolParity ω) z := by
  unfold boolParity conjIf
  have hmod : (Finset.univ.filter (fun j : Fin k => ω j = true)).card % 2 = 0 ∨
      (Finset.univ.filter (fun j : Fin k => ω j = true)).card % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmod with h | h <;> simp [h]

lemma boolParity_update_true {k : ℕ} (ω : Fin k → Bool) (j0 : Fin k) (h0 : ω j0 = false) :
    boolParity (Function.update ω j0 true) = !boolParity ω := by
  unfold boolParity
  have hfilt : Finset.univ.filter (fun j : Fin k => Function.update ω j0 true j = true) =
      insert j0 (Finset.univ.filter (fun j : Fin k => ω j = true)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = j0
    · subst hj; simp [Function.update_self]
    · simp [Function.update_of_ne hj, hj]
  have hnotmem : j0 ∉ Finset.univ.filter (fun j : Fin k => ω j = true) := by
    simp [h0]
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]
  have hmod := Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun j : Fin k => ω j = true)).card
  rcases hmod with h | h <;> simp [Nat.add_mod, h]

/-- Express `finiteCubeBoxPow G` by splitting off any coordinate `i0 : Fin k`:
it is the average over `(a0', a1')` on all other coordinates of `‖r⁻¹ ∑_{x : Fin r} ∏_{ω'} ...‖^2`. -/
lemma finiteCubeBoxPow_eq_avg_norm_sq {k r : ℕ} (hr : 1 ≤ r) (i0 : Fin k)
    (G : (Fin k → Fin r) → ℂ) :
    let rest := Finset.univ.filter (fun ω : Fin k → Bool => ω i0 = false)
    finiteCubeBoxPow G =
      ((r : ℝ) ^ (2 * k))⁻¹ *
        ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
          (if a0 i0 = ⟨0, hr⟩ ∧ a1 i0 = ⟨0, hr⟩ then
            ‖∑ x : Fin r, ∏ ω ∈ rest,
              conjIf (boolParity ω)
                (G (fun j => if j = i0 then x else if ω j then a1 j else a0 j))‖ ^ 2
          else 0) := by
  intro rest
  have hr0 : r ≠ 0 := by omega
  unfold finiteCubeBoxPow
  rw [if_neg hr0]
  congr 1
  -- Rewrite the inner norm squared as a double sum over x0, x1 : Fin r
  have hinner : ∀ a0 a1 : Fin k → Fin r,
      ‖∑ x : Fin r, ∏ ω ∈ rest,
          conjIf (boolParity ω)
            (G (fun j => if j = i0 then x else if ω j then a1 j else a0 j))‖ ^ 2 =
        ∑ x0 : Fin r, ∑ x1 : Fin r,
          RCLike.re (∏ ω : Fin k → Bool,
            let pt : Fin k → Fin r := fun j =>
              if j = i0 then (if ω i0 then x1 else x0) else if ω j then a1 j else a0 j
            if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then G pt else star (G pt)) := by
    intro a0 a1
    rw [norm_sum_sq_eq_double_sum, map_sum]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    congr 1
    rw [star_prod]
    have hsplit : (Finset.univ : Finset (Fin k → Bool)) =
        rest ∪ Finset.univ.filter (fun ω : Fin k → Bool => ω i0 = true) := by
      ext ω; simp [rest]
    have hdisj : Disjoint rest (Finset.univ.filter (fun ω : Fin k → Bool => ω i0 = true)) := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun ω hω => ?_
      have hω0 : ω i0 = false := (Finset.mem_filter.mp hω).2
      rw [conjIf_boolParity_eq]
      congr 2; ext j; by_cases hj : j = i0 <;> simp [hj, hω0]
    · refine Finset.prod_nbij (fun ω => Function.update ω i0 true) ?_ ?_ ?_ ?_
      · intro ω _
        simp [Function.update_self]
      · intro ω1 hω1 ω2 hω2 heq
        have h1 : ω1 i0 = false := (Finset.mem_filter.mp hω1).2
        have h2 : ω2 i0 = false := (Finset.mem_filter.mp hω2).2
        ext j
        by_cases hj : j = i0
        · rw [hj, h1, h2]
        · have := congrFun heq j
          simpa [Function.update_of_ne hj] using this
      · intro ω hω
        have hω1 : ω i0 = true := (Finset.mem_filter.mp hω).2
        refine ⟨Function.update ω i0 false, ?_, ?_⟩
        · simp [rest, Function.update_self]
        · ext j; by_cases hj : j = i0
          · subst hj; simp [Function.update_self, hω1]
          · simp [Function.update_of_ne hj]
      · intro ω hω
        have hω0 : ω i0 = false := (Finset.mem_filter.mp hω).2
        rw [star_conjIf, conjIf_boolParity_eq, boolParity_update_true ω i0 hω0]
        congr 2; ext j; by_cases hj : j = i0
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj]
  -- Now reindex (a0, a1) by separating coordinate i0
  have hreindex : ∀ (f : (Fin k → Fin r) → (Fin k → Fin r) → ℝ),
      ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r, f a0 a1 =
        ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
          if a0 i0 = ⟨0, hr⟩ ∧ a1 i0 = ⟨0, hr⟩ then
            ∑ x0 : Fin r, ∑ x1 : Fin r, f (Function.update a0 i0 x0) (Function.update a1 i0 x1)
          else 0 := by
    intro f
    have hsplit1 : ∀ g : (Fin k → Fin r) → ℝ,
        ∑ a : Fin k → Fin r, g a =
          ∑ a : Fin k → Fin r, if a i0 = ⟨0, hr⟩ then ∑ x : Fin r, g (Function.update a i0 x) else 0 := by
      intro g
      rw [← Finset.sum_filter]
      symm
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun p : Σ _ : Fin k → Fin r, Fin r => Function.update p.1 i0 p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.1 i0 = ⟨0, hr⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).1).2
        have h2 : p2.1 i0 = ⟨0, hr⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).1).2
        have hx : p1.2 = p2.2 := by
          have := congrFun heq i0
          simpa [Function.update_self] using this
        have ha : p1.1 = p2.1 := by
          funext j; by_cases hj : j = i0
          · rw [hj, h1, h2]
          · have := congrFun heq j
            simpa [Function.update_of_ne hj] using this
        cases p1; cases p2; simp only at ha hx; subst ha; subst hx; rfl
      · intro a _
        refine ⟨⟨Function.update a i0 ⟨0, hr⟩, a i0⟩, ?_, ?_⟩
        · simp [Function.update_self]
        · funext j; by_cases hj : j = i0
          · subst hj; simp [Function.update_self]
          · simp [Function.update_of_ne hj]
      · intro _ _; rfl
    rw [hsplit1 (fun a0 => ∑ a1, f a0 a1)]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    by_cases ha0 : a0 i0 = ⟨0, hr⟩
    · simp only [ha0, ite_true]
      rw [Finset.sum_comm]
      have := hsplit1 (fun a1 => ∑ x0 : Fin r, f (Function.update a0 i0 x0) a1)
      rw [this]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      by_cases ha1 : a1 i0 = ⟨0, hr⟩
      · simp only [ha1, and_self, ite_true]
        rw [Finset.sum_comm]
      · simp only [ha1, and_false, ite_false]
    · simp only [ha0, ite_false, false_and, Finset.sum_const_zero]
  rw [hreindex]
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  split_ifs with h
  · rw [hinner a0 a1]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
    congr 1; refine Finset.prod_congr rfl fun ω _ => ?_
    have hpt : (fun j => if ω j then Function.update a1 i0 x1 j else Function.update a0 i0 x0 j) =
        (fun j => if j = i0 then (if ω i0 then x1 else x0) else if ω j then a1 j else a0 j) := by
      ext j; by_cases hj : j = i0
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj, hj]
    simp only [hpt]
  · rfl

lemma finiteCubeBoxPow_nonneg {k r : ℕ} (hk : 1 ≤ k) (G : (Fin k → Fin r) → ℂ) :
    0 ≤ finiteCubeBoxPow G := by
  by_cases hr : r = 0
  · simp [finiteCubeBoxPow, hr]
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
  rw [finiteCubeBoxPow_eq_avg_norm_sq hr1 ⟨0, hk⟩ G]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a0 _ => Finset.sum_nonneg fun a1 _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- **Two-faces inequality (`BE:eq:twofaces`, `L4553-L4576`):**
On independent uniform coordinates `a : Fin k → Fin r` and `v : Fin r` (`k ≥ 2`, `r ≥ 1`),
let `F : Fin k → (Fin k → Fin r) → Fin r → ℂ` be such that `F i` does not depend on `a i`,
and let `D : (Fin k → Fin r) → ℂ`. Assume `‖F i · ·‖ ≤ 1` for `i ≥ 2`. Then
`‖(r^{-(k+1)}) ∑_{a, v} D(a) ∏_i F_i(a, v)‖ ≤ ‖D‖_2 * ‖F_0‖_□ * ‖F_1‖_□`. -/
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
  intro F0cube F1cube
  have hk1 : 1 ≤ k := by omega
  have hF0_nn : 0 ≤ finiteCubeBoxPow F0cube := finiteCubeBoxPow_nonneg hk1 F0cube
  have hF1_nn : 0 ≤ finiteCubeBoxPow F1cube := finiteCubeBoxPow_nonneg hk1 F1cube
  refine ⟨hF0_nn, hF1_nn, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Cauchy-Schwarz in `a` removes `D`
  let E0 : ℝ := ((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v‖ ^ 2
  have hE0_nn : 0 ≤ E0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hstep1 : ‖((r : ℂ) ^ (k + 1))⁻¹ *
        ∑ a : Fin k → Fin r, ∑ v : Fin r, D a * ∏ i : Fin k, F i a v‖ ≤
      Real.sqrt (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖D a‖ ^ 2) * Real.sqrt E0 := by
    have hfactor : ((r : ℂ) ^ (k + 1))⁻¹ *
          ∑ a : Fin k → Fin r, ∑ v : Fin r, D a * ∏ i : Fin k, F i a v =
        ((r : ℂ) ^ k)⁻¹ *
          ∑ a : Fin k → Fin r, D a * (((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v) := by
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [pow_succ, mul_inv, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
      ring
    rw [hfactor, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hcs := finset_cauchy_schwarz_complex Finset.univ D
      (fun a => ((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v)
    have hsq : (((r : ℝ) ^ k)⁻¹ * ‖∑ a : Fin k → Fin r, D a * (((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v)‖) ^ 2 ≤
        (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖D a‖ ^ 2) * E0 := by
      dsimp only [E0]
      calc (((r : ℝ) ^ k)⁻¹ * ‖∑ a : Fin k → Fin r, D a * (((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v)‖) ^ 2
          = ((r : ℝ) ^ k)⁻¹ * ((r : ℝ) ^ k)⁻¹ *
            ‖∑ a : Fin k → Fin r, D a * (((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v)‖ ^ 2 := by ring
        _ ≤ ((r : ℝ) ^ k)⁻¹ * ((r : ℝ) ^ k)⁻¹ *
            ((∑ a : Fin k → Fin r, ‖D a‖ ^ 2) *
              (∑ a : Fin k → Fin r, ‖((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v‖ ^ 2)) := by
            gcongr
        _ = (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖D a‖ ^ 2) *
            (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a v‖ ^ 2) := by
            ring
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _)),
      Real.sqrt_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hsqrt
    exact hsqrt
  -- Now define the stage averages `stageAvg m` for `0 ≤ m ≤ k - 2`
  let Corners (m : ℕ) : Finset (Fin k → Bool) :=
    Finset.univ.filter (fun ω : Fin k → Bool => ∀ j : Fin k, ¬ (2 ≤ j.1 ∧ j.1 < m + 2) → ω j = false)
  let active (m : ℕ) : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k => i.1 < 2 ∨ m + 2 ≤ i.1)
  let coord (m : ℕ) (a0 a1 : Fin k → Fin r) (ω : Fin k → Bool) : Fin k → Fin r :=
    fun j => if 2 ≤ j.1 ∧ j.1 < m + 2 ∧ ω j = true then a1 j else a0 j
  let vcoord (v0 v1 : Fin r) (ωv : Bool) : Fin r := if ωv then v1 else v0
  let par (ωv : Bool) (ω : Fin k → Bool) : Bool := xor ωv (boolParity ω)
  let stageAvg (m : ℕ) : ℝ :=
    ((r : ℝ) ^ (2 + 2 * k))⁻¹ *
      ∑ v0 : Fin r, ∑ v1 : Fin r, ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
        RCLike.re (∏ i ∈ active m, ∏ ωv : Bool, ∏ ω ∈ Corners m,
          conjIf (par ωv ω) (F i (coord m a0 a1 ω) (vcoord v0 v1 ωv)))
  -- Base case: E0 = stageAvg 0
  have hE0_eq : E0 = stageAvg 0 := by
    have hact0 : active 0 = Finset.univ := by
      ext i; simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hcor0 : Corners 0 = {fun _ => false} := by
      ext ω
      simp only [Corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext j; exact h j (by intro h12; exact absurd h12.2 (not_lt_of_ge h12.1))
      · rintro rfl j _; rfl
    have hpar0 : ∀ ωv : Bool, par ωv (fun _ => false) = ωv := fun ωv => by
      dsimp only [par, boolParity]
      have hcard : (Finset.univ.filter (fun _ : Fin k => false = true)).card = 0 := by simp
      rw [hcard]; cases ωv <;> rfl
    dsimp only [stageAvg]
    rw [hact0, hcor0]
    have hterm : ∀ (v0 v1 : Fin r) (a0 a1 : Fin k → Fin r),
        RCLike.re (∏ i : Fin k, ∏ ωv : Bool, ∏ ω ∈ ({fun _ => false} : Finset (Fin k → Bool)),
          conjIf (par ωv ω) (F i (coord 0 a0 a1 ω) (vcoord v0 v1 ωv))) =
        RCLike.re ((∏ i : Fin k, F i a0 v0) * star (∏ i : Fin k, F i a0 v1)) := by
      intro v0 v1 a0 a1
      congr 1
      have h1 : ∀ i : Fin k,
          (∏ ωv : Bool, ∏ ω ∈ ({fun _ => false} : Finset (Fin k → Bool)),
            conjIf (par ωv ω) (F i (coord 0 a0 a1 ω) (vcoord v0 v1 ωv))) =
          F i a0 v0 * star (F i a0 v1) := fun i => by
        rw [Fintype.prod_bool]
        have hc : coord 0 a0 a1 (fun _ => false) = a0 := by funext j; simp [coord]
        simp only [Finset.prod_singleton, hpar0, conjIf_false, conjIf_true, vcoord, hc]
        simp [mul_comm]
      simp_rw [h1, Finset.prod_mul_distrib, star_prod]
    simp_rw [hterm]
    -- Sum over dummy `a1` multiplies by `r^k`
    have hcard_a1 : (Finset.univ : Finset (Fin k → Fin r)).card = r ^ k := by
      simp [Fintype.card_pi]
    have hsum_a1 : ∀ v0 v1 a0,
        (∑ _a1 : Fin k → Fin r, RCLike.re ((∏ i : Fin k, F i a0 v0) * star (∏ i : Fin k, F i a0 v1))) =
        ((r : ℝ) ^ k) * RCLike.re ((∏ i : Fin k, F i a0 v0) * star (∏ i : Fin k, F i a0 v1)) := by
      intro v0 v1 a0
      simp only [Finset.sum_const, hcard_a1, nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hsum_a1, ← Finset.mul_sum]
    have hnorm_v : ∀ a0 : Fin k → Fin r,
        ‖((r : ℂ)⁻¹) * ∑ v : Fin r, ∏ i : Fin k, F i a0 v‖ ^ 2 =
        ((r : ℝ) ^ 2)⁻¹ * ∑ v0 : Fin r, ∑ v1 : Fin r,
          RCLike.re ((∏ i : Fin k, F i a0 v0) * star (∏ i : Fin k, F i a0 v1)) := fun a0 => by
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, norm_sum_sq_eq_double_sum]
      simp only [map_sum]
    dsimp only [E0]
    simp_rw [hnorm_v, ← Finset.mul_sum]
    have hswap : ∑ v0 : Fin r, ∑ v1 : Fin r, ∑ a0 : Fin k → Fin r,
          RCLike.re ((∏ i : Fin k, F i a0 v0) * star (∏ i : Fin k, F i a0 v1)) =
        ∑ a0 : Fin k → Fin r, ∑ v0 : Fin r, ∑ v1 : Fin r,
          RCLike.re ((∏ i : Fin k, F i a0 v0) * star (∏ i : Fin k, F i a0 v1)) := by
      trans ∑ v0 : Fin r, ∑ a0 : Fin k → Fin r, ∑ v1 : Fin r,
          RCLike.re ((∏ i : Fin k, F i a0 v0) * star (∏ i : Fin k, F i a0 v1))
      · refine Finset.sum_congr rfl fun v0 _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hpow : ((r : ℝ) ^ (2 + 2 * k))⁻¹ * (r : ℝ) ^ k = ((r : ℝ) ^ k)⁻¹ * ((r : ℝ) ^ 2)⁻¹ := by
      rw [pow_add, two_mul, pow_add]
      field_simp
    rw [← mul_assoc, ← hpow, mul_assoc]
  -- Inductive step: for m < k - 2, (stageAvg m)^2 ≤ stageAvg (m + 1)
  have hstep_m : ∀ m : ℕ, m < k - 2 → (stageAvg m) ^ 2 ≤ stageAvg (m + 1) := by
    intro m hm
    let jm : Fin k := ⟨m + 2, by omega⟩
    have hact_split : active m = insert jm (active (m + 1)) := by
      ext i
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
      omega
    have hjm_notmem : jm ∉ active (m + 1) := by
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, jm]
      omega
    -- Factor `jm` does not depend on `a0 jm` or `a1 jm`
    let g_jm (v0 v1 : Fin r) (a0 a1 : Fin k → Fin r) : ℂ :=
      ∏ ωv : Bool, ∏ ω ∈ Corners m,
        conjIf (par ωv ω) (F jm (coord m a0 a1 ω) (vcoord v0 v1 ωv))
    let h_rest (v0 v1 : Fin r) (a0 a1 : Fin k → Fin r) : ℂ :=
      ∏ i ∈ active (m + 1), ∏ ωv : Bool, ∏ ω ∈ Corners m,
        conjIf (par ωv ω) (F i (coord m a0 a1 ω) (vcoord v0 v1 ωv))
    have hg_indep : ∀ v0 v1 a0 a1 x, g_jm v0 v1 (Function.update a0 jm x) a1 = g_jm v0 v1 a0 a1 := by
      intro v0 v1 a0 a1 x
      dsimp only [g_jm]
      refine Finset.prod_congr rfl fun ωv _ => Finset.prod_congr rfl fun ω _ => ?_
      congr 1
      refine hF_indep jm _ _ _ fun j hj => ?_
      simp only [coord, Function.update_of_ne hj]
    have hg_norm : ∀ v0 v1 a0 a1, ‖g_jm v0 v1 a0 a1‖ ≤ 1 := by
      intro v0 v1 a0 a1
      dsimp only [g_jm]
      rw [norm_prod]
      refine prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun ωv _ => ?_
      rw [norm_prod]
      refine prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun ω _ => ?_
      rw [norm_conjIf]
      exact hF_bdd jm (by simp [jm]) _ _
    have hsplit_a0 : ∀ (φ : (Fin k → Fin r) → ℝ),
        ∑ a0 : Fin k → Fin r, φ a0 =
          ∑ a0 : Fin k → Fin r, if a0 jm = ⟨0, hr⟩ then ∑ x : Fin r, φ (Function.update a0 jm x) else 0 := by
      intro φ
      rw [← Finset.sum_filter]
      symm
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun p : Σ _ : Fin k → Fin r, Fin r => Function.update p.1 jm p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.1 jm = ⟨0, hr⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).1).2
        have h2 : p2.1 jm = ⟨0, hr⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).1).2
        have hx : p1.2 = p2.2 := by have := congrFun heq jm; simpa [Function.update_self] using this
        have ha : p1.1 = p2.1 := by
          funext j; by_cases hj : j = jm
          · rw [hj, h1, h2]
          · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
        cases p1; cases p2; simp only at ha hx; subst ha; subst hx; rfl
      · intro a _
        refine ⟨⟨Function.update a jm ⟨0, hr⟩, a jm⟩, ?_, ?_⟩
        · simp [Function.update_self]
        · funext j; by_cases hj : j = jm
          · subst hj; simp [Function.update_self]
          · simp [Function.update_of_ne hj]
      · intro _ _; rfl
    have hstage_eq : stageAvg m =
        ((r : ℝ) ^ (2 + 2 * k))⁻¹ *
          ∑ v0 : Fin r, ∑ v1 : Fin r, ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
            (if a0 jm = ⟨0, hr⟩ then
              RCLike.re (g_jm v0 v1 a0 a1 * ∑ x : Fin r, h_rest v0 v1 (Function.update a0 jm x) a1)
            else 0) := by
      dsimp only [stageAvg]
      congr 1
      refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ => ?_
      rw [hsplit_a0]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      split_ifs with ha0
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hact_split, Finset.prod_insert hjm_notmem]
        exact congrArg RCLike.re (congrArg (· * _) (hg_indep v0 v1 a0 a1 x))
      · simp
    -- Apply Cauchy-Schwarz over the product index `I := Fin r × Fin r × {a0 | a0 jm = 0} × (Fin k → Fin r)`
    let Iset : Finset (Fin r × Fin r × (Fin k → Fin r) × (Fin k → Fin r)) :=
      Finset.univ.filter (fun p => p.2.2.1 jm = ⟨0, hr⟩)
    have hcard_I : (Iset.card : ℝ) = (r : ℝ) ^ (1 + 2 * k) := by
      have hcard_a0 : ((Finset.univ : Finset (Fin k → Fin r)).filter (fun a0 => a0 jm = ⟨0, hr⟩)).card = r ^ (k - 1) := by
        have hmul : r * ((Finset.univ : Finset (Fin k → Fin r)).filter (fun a0 => a0 jm = ⟨0, hr⟩)).card = r ^ k := by
          have h1 := hsplit_a0 (fun _ => (1 : ℝ))
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, mul_one] at h1
          have h2 : ∑ a0 : Fin k → Fin r, (if a0 jm = ⟨0, hr⟩ then (r : ℝ) else 0) =
              (((Finset.univ : Finset (Fin k → Fin r)).filter (fun a0 => a0 jm = ⟨0, hr⟩)).card : ℝ) * (r : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [h2] at h1
          have hreal : (r : ℝ) * (((Finset.univ : Finset (Fin k → Fin r)).filter (fun a0 => a0 jm = ⟨0, hr⟩)).card : ℝ) = (r : ℝ) ^ k := by
            rw [mul_comm]; simpa [Nat.cast_pow] using h1.symm
          exact_mod_cast hreal
        have hk_eq : r ^ k = r * r ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hk_eq] at hmul
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hprod : Iset = (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r)) ×ˢ
          ((Finset.univ : Finset (Fin k → Fin r)).filter (fun a0 => a0 jm = ⟨0, hr⟩)) ×ˢ
          (Finset.univ : Finset (Fin k → Fin r)) := by
        ext ⟨v0, v1, a0, a1⟩; simp [Iset]
      rw [hprod, Finset.card_product, Finset.card_product, Finset.card_product, hcard_a0]
      simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Nat.cast_mul, Nat.cast_pow]
      have hk_exp : (r : ℝ) * ((r : ℝ) * ((r : ℝ) ^ (k - 1) * (r : ℝ) ^ k)) = (r : ℝ) ^ (1 + 2 * k) := by
        have h1 : (r : ℝ) * (r : ℝ) ^ (k - 1) = (r : ℝ) ^ k := by
          rw [← pow_succ', show k - 1 + 1 = k by omega]
        calc (r : ℝ) * ((r : ℝ) * ((r : ℝ) ^ (k - 1) * (r : ℝ) ^ k))
            = (r : ℝ) * (((r : ℝ) * (r : ℝ) ^ (k - 1)) * (r : ℝ) ^ k) := by ring
          _ = (r : ℝ) * ((r : ℝ) ^ k * (r : ℝ) ^ k) := by rw [h1]
          _ = (r : ℝ) ^ (1 + 2 * k) := by rw [pow_add, pow_one, two_mul, pow_add]
      exact hk_exp
    have hstage_le : (stageAvg m) ^ 2 ≤
        ((r : ℝ) ^ (3 + 2 * k))⁻¹ *
          ∑ p ∈ Iset, ‖∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2 := by
      have hrew : stageAvg m = ((r : ℝ) ^ (2 + 2 * k))⁻¹ *
          RCLike.re (∑ p ∈ Iset, g_jm p.1 p.2.1 p.2.2.1 p.2.2.2 *
            ∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2) := by
        rw [hstage_eq, map_sum]
        congr 1
        simp only [Iset, Finset.sum_filter, Fintype.sum_prod_type, apply_ite RCLike.re, map_zero]
      rw [hrew]
      have hre_le : |RCLike.re (∑ p ∈ Iset, g_jm p.1 p.2.1 p.2.2.1 p.2.2.2 *
            ∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2)| ≤
          ‖∑ p ∈ Iset, g_jm p.1 p.2.1 p.2.2.1 p.2.2.2 *
            ∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ :=
        RCLike.abs_re_le_norm _
      have hcs := finset_cauchy_schwarz_complex Iset
        (fun p => g_jm p.1 p.2.1 p.2.2.1 p.2.2.2)
        (fun p => ∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2)
      have hg_sum : ∑ p ∈ Iset, ‖g_jm p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ 2 ≤ (r : ℝ) ^ (1 + 2 * k) := by
        calc ∑ p ∈ Iset, ‖g_jm p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ 2
            ≤ ∑ _p ∈ Iset, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
              have h1 := hg_norm p.1 p.2.1 p.2.2.1 p.2.2.2
              nlinarith [norm_nonneg (g_jm p.1 p.2.1 p.2.2.1 p.2.2.2)]
          _ = (Iset.card : ℝ) := by simp
          _ = (r : ℝ) ^ (1 + 2 * k) := hcard_I
      have hsq1 : (RCLike.re (∑ p ∈ Iset, g_jm p.1 p.2.1 p.2.2.1 p.2.2.2 *
            ∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2)) ^ 2 ≤
          (r : ℝ) ^ (1 + 2 * k) *
            ∑ p ∈ Iset, ‖∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2 := by
        calc (RCLike.re _) ^ 2 = |RCLike.re _| ^ 2 := (sq_abs _).symm
          _ ≤ ‖∑ p ∈ Iset, g_jm p.1 p.2.1 p.2.2.1 p.2.2.2 *
                ∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hre_le 2
          _ ≤ (∑ p ∈ Iset, ‖g_jm p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ 2) *
              (∑ p ∈ Iset, ‖∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2) := hcs
          _ ≤ (r : ℝ) ^ (1 + 2 * k) * _ :=
              mul_le_mul_of_nonneg_right hg_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc (((r : ℝ) ^ (2 + 2 * k))⁻¹ * RCLike.re _) ^ 2
          = ((r : ℝ) ^ (2 + 2 * k))⁻¹ ^ 2 * (RCLike.re _) ^ 2 := by ring
        _ ≤ ((r : ℝ) ^ (2 + 2 * k))⁻¹ ^ 2 *
            ((r : ℝ) ^ (1 + 2 * k) *
              ∑ p ∈ Iset, ‖∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ = ((r : ℝ) ^ (3 + 2 * k))⁻¹ *
            ∑ p ∈ Iset, ‖∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2 := by
            have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
            have hexp : ((r : ℝ) ^ (2 + 2 * k))⁻¹ ^ 2 * (r : ℝ) ^ (1 + 2 * k) = ((r : ℝ) ^ (3 + 2 * k))⁻¹ := by
              have h2 : (r : ℝ) ^ ((2 + 2 * k) * 2) = (r : ℝ) ^ (1 + 2 * k) * (r : ℝ) ^ (3 + 2 * k) := by
                rw [← pow_add]; congr 1; omega
              rw [inv_pow, ← pow_mul, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hr_ne),
                h2, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr_ne), mul_one]
            rw [← mul_assoc, hexp]
    -- Show RHS equals `stageAvg (m + 1)`!
    have hrhs_eq : ((r : ℝ) ^ (3 + 2 * k))⁻¹ *
          ∑ p ∈ Iset, ‖∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2 =
        stageAvg (m + 1) := by
      -- Notice `h_rest` does NOT depend on `a1 jm`, so `a1 jm` is summed trivially (factor `r`),
      -- while `x0, x1` fill in `a0 jm` and `a1 jm` in `stageAvg (m + 1)`!
      have hrest_indep_a1 : ∀ v0 v1 a0 a1 y,
          h_rest v0 v1 a0 (Function.update a1 jm y) = h_rest v0 v1 a0 a1 := by
        intro v0 v1 a0 a1 y
        dsimp only [h_rest]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun ωv _ =>
          Finset.prod_congr rfl fun ω _ => ?_
        congr 2; ext j; dsimp only [coord]
        split_ifs with h1
        · have hj : j ≠ jm := by intro heq; subst heq; simp [jm] at h1
          rw [Function.update_of_ne hj]
        · rfl
      have hprod_expand : ∀ v0 v1 a0 a1 x0 x1,
          h_rest v0 v1 (Function.update a0 jm x0) a1 * star (h_rest v0 v1 (Function.update a0 jm x1) a1) =
          ∏ i ∈ active (m + 1), ∏ ωv : Bool, ∏ ω ∈ Corners (m + 1),
            conjIf (par ωv ω)
              (F i (coord (m + 1) (Function.update a0 jm x0) (Function.update a1 jm x1) ω) (vcoord v0 v1 ωv)) := by
        intro v0 v1 a0 a1 x0 x1
        dsimp only [h_rest]
        rw [star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ωv _ => ?_
        rw [star_prod]
        have hcor_split : Corners (m + 1) =
            Corners m ∪ (Corners (m + 1)).filter (fun ω => ω jm = true) := by
          ext ω
          simp only [Corners, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            by_cases hjm : ω jm = true
            · exact Or.inr ⟨h, hjm⟩
            · left
              intro j hj
              by_cases hj' : j = jm
              · subst hj'; exact Bool.eq_false_iff.mpr hjm
              · exact h j (by simp only [Fin.ext_iff, jm] at hj'; omega)
          · rintro (h | ⟨h, _⟩)
            · intro j hj; exact h j (by omega)
            · exact h
        have hcor_disj : Disjoint (Corners m) ((Corners (m + 1)).filter (fun ω => ω jm = true)) := by
          rw [Finset.disjoint_left]
          intro ω h1 h2
          have h1' : ω jm = false := (Finset.mem_filter.mp h1).2 jm (by simp [jm])
          have h2' : ω jm = true := (Finset.mem_filter.mp h2).2
          rw [h1'] at h2'; cases h2'
        rw [hcor_split, Finset.prod_union hcor_disj]
        congr 1
        · refine Finset.prod_congr rfl fun ω hω => ?_
          congr 2; ext j; dsimp only [coord]
          have hω0 : ω jm = false := (Finset.mem_filter.mp hω).2 jm (by simp [jm])
          by_cases hj : j = jm
          · subst hj; simp [jm, hω0, Function.update_self]
          · have hj_val : j.1 ≠ m + 2 := fun heq => hj (Fin.ext heq)
            simp only [Function.update_of_ne hj]
            have hcond : (2 ≤ j.1 ∧ j.1 < m + 2 ∧ ω j = true) ↔ (2 ≤ j.1 ∧ j.1 < m + 1 + 2 ∧ ω j = true) := by
              by_cases hωj : ω j = true <;> simp [hωj] <;> omega
            simp only [hcond]
        · refine Finset.prod_nbij (fun ω => Function.update ω jm true) ?_ ?_ ?_ ?_
          · intro ω hω
            simp only [Finset.mem_coe, Finset.mem_filter, Corners, Finset.mem_univ, true_and,
              Function.update_self, and_true]
            intro j hj
            have hne : j ≠ jm := by intro heq; subst heq; simp [jm] at hj
            rw [Function.update_of_ne hne]
            exact (Finset.mem_filter.mp hω).2 j (by omega)
          · intro ω1 hω1 ω2 hω2 heq
            have h1 : ω1 jm = false := (Finset.mem_filter.mp hω1).2 jm (by simp [jm])
            have h2 : ω2 jm = false := (Finset.mem_filter.mp hω2).2 jm (by simp [jm])
            funext j; by_cases hj : j = jm
            · rw [hj, h1, h2]
            · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
          · intro ω hω
            have hω1 : ω jm = true := (Finset.mem_filter.mp hω).2
            have hωm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
            refine ⟨Function.update ω jm false, ?_, ?_⟩
            · simp only [Finset.mem_coe, Corners, Finset.mem_filter, Finset.mem_univ, true_and]
              intro j hj
              by_cases hne : j = jm
              · subst hne; simp [Function.update_self]
              · rw [Function.update_of_ne hne]
                exact hωm1 j (by simp only [Fin.ext_iff, jm] at hne; omega)
            · funext j; by_cases hne : j = jm
              · subst hne; simp [Function.update_self, hω1]
              · simp [Function.update_of_ne hne]
          · intro ω hω
            have hω0 : ω jm = false := (Finset.mem_filter.mp hω).2 jm (by simp [jm])
            rw [star_conjIf]
            have hpar_flip : par ωv (Function.update ω jm true) = !(par ωv ω) := by
              dsimp only [par]
              rw [boolParity_update_true ω jm hω0]
              cases ωv <;> cases boolParity ω <;> rfl
            rw [hpar_flip]
            congr 2; funext j; dsimp only [coord]
            by_cases hj : j = jm
            · subst hj; simp [jm, Function.update_self]
            · have hj_val : j.1 ≠ m + 2 := fun heq => hj (Fin.ext heq)
              simp only [Function.update_of_ne hj]
              have hcond : (2 ≤ j.1 ∧ j.1 < m + 2 ∧ ω j = true) ↔ (2 ≤ j.1 ∧ j.1 < m + 1 + 2 ∧ ω j = true) := by
                by_cases hωj : ω j = true <;> simp [hωj] <;> omega
              simp only [hcond]
      -- Expand norm squared and reindex
      have hsum_Iset : ∑ p ∈ Iset, ‖∑ x : Fin r, h_rest p.1 p.2.1 (Function.update p.2.2.1 jm x) p.2.2.2‖ ^ 2 =
          (r : ℝ) * ∑ v0 : Fin r, ∑ v1 : Fin r, ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
            RCLike.re (∏ i ∈ active (m + 1), ∏ ωv : Bool, ∏ ω ∈ Corners (m + 1),
              conjIf (par ωv ω) (F i (coord (m + 1) a0 a1 ω) (vcoord v0 v1 ωv))) := by
        simp only [Iset, Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v1 _ => ?_
        -- On RHS, split both a0 and a1 along jm
        rw [hsplit_a0 (fun a0 => ∑ a1, RCLike.re (∏ i ∈ active (m + 1), ∏ ωv : Bool, ∏ ω ∈ Corners (m + 1),
            conjIf (par ωv ω) (F i (coord (m + 1) a0 a1 ω) (vcoord v0 v1 ωv)))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a0 _ => ?_
        split_ifs with ha0
        · -- On LHS, split a1 along jm (where a1 jm is dummy -> gives factor r!)
          rw [hsplit_a0 (fun a1 => ‖∑ x : Fin r, h_rest v0 v1 (Function.update a0 jm x) a1‖ ^ 2)]
          have hlhs_a1 : ∀ a1 : Fin k → Fin r,
              (if a1 jm = ⟨0, hr⟩ then ∑ y : Fin r, ‖∑ x : Fin r, h_rest v0 v1 (Function.update a0 jm x) (Function.update a1 jm y)‖ ^ 2 else 0) =
              (r : ℝ) * (if a1 jm = ⟨0, hr⟩ then ‖∑ x : Fin r, h_rest v0 v1 (Function.update a0 jm x) a1‖ ^ 2 else 0) := by
            intro a1; split_ifs with ha1
            · simp_rw [hrest_indep_a1]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            · rw [mul_zero]
          rw [Finset.sum_congr rfl fun a1 _ => hlhs_a1 a1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          rw [hsplit_a0 (fun a1 => ∑ x0 : Fin r, RCLike.re (∏ i ∈ active (m + 1), ∏ ωv : Bool, ∏ ω ∈ Corners (m + 1),
              conjIf (par ωv ω) (F i (coord (m + 1) (Function.update a0 jm x0) a1 ω) (vcoord v0 v1 ωv))))]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          split_ifs with ha1
          · rw [norm_sum_sq_eq_double_sum, map_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [hprod_expand v0 v1 a0 a1 x1 x0]
          · rfl
        · simp
      rw [hsum_Iset]
      dsimp only [stageAvg]
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      have hpow : ((r : ℝ) ^ (3 + 2 * k))⁻¹ * (r : ℝ) = ((r : ℝ) ^ (2 + 2 * k))⁻¹ := by
        rw [show 3 + 2 * k = (2 + 2 * k) + 1 by omega, pow_succ]
        field_simp
      rw [← mul_assoc, hpow]
    exact hstage_le.trans_eq hrhs_eq
  -- Combine inductive steps: E0 ^ (2 ^ (k - 2)) ≤ stageAvg (k - 2)
  have hpow_chain : ∀ m : ℕ, m ≤ k - 2 → E0 ^ (2 ^ m) ≤ stageAvg m := by
    intro m hm
    induction m with
    | zero => simpa using hE0_eq.le
    | succ m ih =>
      have hm' : m < k - 2 := by omega
      have h1 := ih (by omega)
      have hsq : (E0 ^ (2 ^ m)) ^ 2 ≤ (stageAvg m) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hE0_nn _) h1 2
      have hpow_eq : (E0 ^ (2 ^ m)) ^ 2 = E0 ^ (2 ^ (m + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [hpow_eq] at hsq
      exact hsq.trans (hstep_m m hm')
  -- Final Cauchy-Schwarz at m = k - 2: (stageAvg (k - 2)) ^ 2 ≤ finiteCubeBoxPow F0cube * finiteCubeBoxPow F1cube
  have hfinal : (stageAvg (k - 2)) ^ 2 ≤ finiteCubeBoxPow F0cube * finiteCubeBoxPow F1cube := by
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
    have hact_end : active (k - 2) = {i0, i1} := by
      ext i
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i1]
      omega
    -- Define G0 and G1 as functions of `b = (v0, v1, a0_rest, a1_rest)` with `a0 i0 = a0 i1 = a1 i0 = a1 i1 = 0`
    let Bset : Finset (Fin r × Fin r × (Fin k → Fin r) × (Fin k → Fin r)) :=
      Finset.univ.filter (fun p => p.2.2.1 i0 = ⟨0, hr⟩ ∧ p.2.2.1 i1 = ⟨0, hr⟩ ∧
        p.2.2.2 i0 = ⟨0, hr⟩ ∧ p.2.2.2 i1 = ⟨0, hr⟩)
    let G0 (p : Fin r × Fin r × (Fin k → Fin r) × (Fin k → Fin r)) : ℂ :=
      ∑ x1 : Fin r, ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
        conjIf (par ωv ω)
          (F i0 (coord (k - 2) (Function.update p.2.2.1 i1 x1) p.2.2.2 ω) (vcoord p.1 p.2.1 ωv))
    let G1 (p : Fin r × Fin r × (Fin k → Fin r) × (Fin k → Fin r)) : ℂ :=
      ∑ x0 : Fin r, ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
        conjIf (par ωv ω)
          (F i1 (coord (k - 2) (Function.update p.2.2.1 i0 x0) p.2.2.2 ω) (vcoord p.1 p.2.1 ωv))
    have hstage_end_eq : stageAvg (k - 2) =
        ((r : ℝ) ^ (2 * k))⁻¹ * RCLike.re (∑ p ∈ Bset, G0 p * G1 p) := by
      have hsplit_coord : ∀ (idx : Fin k) (φ : (Fin k → Fin r) → ℝ),
          ∑ a : Fin k → Fin r, φ a =
            ∑ a : Fin k → Fin r, if a idx = ⟨0, hr⟩ then ∑ x : Fin r, φ (Function.update a idx x) else 0 := by
        intro idx φ
        rw [← Finset.sum_filter]; symm; rw [Finset.sum_sigma']
        refine Finset.sum_nbij (fun q : Σ _ : Fin k → Fin r, Fin r => Function.update q.1 idx q.2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro q1 hq1 q2 hq2 heq
          have h1 : q1.1 idx = ⟨0, hr⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq1).1).2
          have h2 : q2.1 idx = ⟨0, hr⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq2).1).2
          have hx : q1.2 = q2.2 := by have := congrFun heq idx; simpa [Function.update_self] using this
          have ha : q1.1 = q2.1 := by
            funext j; by_cases hj : j = idx
            · rw [hj, h1, h2]
            · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
          cases q1; cases q2; simp only at ha hx; subst ha; subst hx; rfl
        · intro a _
          refine ⟨⟨Function.update a idx ⟨0, hr⟩, a idx⟩, ?_, ?_⟩
          · simp [Function.update_self]
          · funext j; by_cases hj : j = idx
            · subst hj; simp [Function.update_self]
            · simp [Function.update_of_ne hj]
        · intro _ _; rfl
      have hindep_a1 : ∀ v0 v1 a0 a1 (idx : Fin k) (hidx : idx.1 < 2) y,
          (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
            conjIf (par ωv ω) (F i (coord (k - 2) a0 (Function.update a1 idx y) ω) (vcoord v0 v1 ωv))) =
          (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
            conjIf (par ωv ω) (F i (coord (k - 2) a0 a1 ω) (vcoord v0 v1 ωv))) := by
        intro v0 v1 a0 a1 idx hidx y
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun ωv _ =>
          Finset.prod_congr rfl fun ω _ => ?_
        congr 2; ext j; dsimp only [coord]
        split_ifs with h1
        · have hj : j ≠ idx := by intro heq; subst heq; omega
          rw [Function.update_of_ne hj]
        · rfl
      dsimp only [stageAvg]
      have hfactor_sum :
          ∑ v0 : Fin r, ∑ v1 : Fin r, ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
            RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
              conjIf (par ωv ω) (F i (coord (k - 2) a0 a1 ω) (vcoord v0 v1 ωv))) =
          (r : ℝ) ^ 2 * RCLike.re (∑ p ∈ Bset, G0 p * G1 p) := by
        -- Factor out the dummy variables a1 i0 and a1 i1, and split a0 along i0, i1
        have hinner_a1 : ∀ v0 v1 a0,
            ∑ a1 : Fin k → Fin r,
              RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                conjIf (par ωv ω) (F i (coord (k - 2) a0 a1 ω) (vcoord v0 v1 ωv))) =
            (r : ℝ) ^ 2 * ∑ a1 : Fin k → Fin r,
              if a1 i0 = ⟨0, hr⟩ ∧ a1 i1 = ⟨0, hr⟩ then
                RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                  conjIf (par ωv ω) (F i (coord (k - 2) a0 a1 ω) (vcoord v0 v1 ωv)))
              else 0 := by
          intro v0 v1 a0
          rw [hsplit_coord i0]
          have h1 : ∀ a1 : Fin k → Fin r,
              (if a1 i0 = ⟨0, hr⟩ then ∑ y0 : Fin r,
                RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                  conjIf (par ωv ω) (F i (coord (k - 2) a0 (Function.update a1 i0 y0) ω) (vcoord v0 v1 ωv)))
              else 0) =
              (r : ℝ) * (if a1 i0 = ⟨0, hr⟩ then
                RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                  conjIf (par ωv ω) (F i (coord (k - 2) a0 a1 ω) (vcoord v0 v1 ωv)))
              else 0) := fun a1 => by
            split_ifs with h
            · simp_rw [hindep_a1 v0 v1 a0 a1 i0 (by simp [i0])]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            · rw [mul_zero]
          rw [Finset.sum_congr rfl fun a1 _ => h1 a1, ← Finset.mul_sum]
          rw [hsplit_coord i1]
          have h2 : ∀ a1 : Fin k → Fin r,
              (if a1 i1 = ⟨0, hr⟩ then ∑ y1 : Fin r,
                (if Function.update a1 i1 y1 i0 = ⟨0, hr⟩ then
                  RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                    conjIf (par ωv ω) (F i (coord (k - 2) a0 (Function.update a1 i1 y1) ω) (vcoord v0 v1 ωv)))
                else 0)
              else 0) =
              (r : ℝ) * (if a1 i0 = ⟨0, hr⟩ ∧ a1 i1 = ⟨0, hr⟩ then
                RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                  conjIf (par ωv ω) (F i (coord (k - 2) a0 a1 ω) (vcoord v0 v1 ωv)))
              else 0) := fun a1 => by
            by_cases h11 : a1 i1 = ⟨0, hr⟩
            · simp only [h11, if_true, and_true, Function.update_of_ne hi01]
              by_cases h10 : a1 i0 = ⟨0, hr⟩
              · simp only [h10, if_true]
                simp_rw [hindep_a1 v0 v1 a0 a1 i1 (by simp [i1])]
                simp [Finset.sum_const, nsmul_eq_mul]
              · simp [h10]
            · simp [h11]
          rw [Finset.sum_congr rfl fun a1 _ => h2 a1, ← Finset.mul_sum, ← mul_assoc, sq]
        simp_rw [hinner_a1, ← Finset.mul_sum]
        congr 1
        rw [map_sum]
        simp only [Bset, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ => ?_
        -- Now split a0 along i0, then i1
        rw [hsplit_coord i0]
        rw [hsplit_coord i1 (fun a0 => if a0 i0 = ⟨0, hr⟩ then ∑ x0 : Fin r, ∑ a1 : Fin k → Fin r,
          (if a1 i0 = ⟨0, hr⟩ ∧ a1 i1 = ⟨0, hr⟩ then
            RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
              conjIf (par ωv ω) (F i (coord (k - 2) (Function.update a0 i0 x0) a1 ω) (vcoord v0 v1 ωv)))
          else 0) else 0)]
        refine Finset.sum_congr rfl fun a0 _ => ?_
        by_cases ha01 : a0 i1 = ⟨0, hr⟩
        · simp only [ha01, if_true, Function.update_of_ne hi01]
          by_cases ha00 : a0 i0 = ⟨0, hr⟩
          · simp only [ha00, if_true, true_and]
            rw [Finset.sum_comm]
            trans ∑ a1 : Fin k → Fin r, if a1 i0 = ⟨0, hr⟩ ∧ a1 i1 = ⟨0, hr⟩ then
              RCLike.re (G0 (v0, v1, a0, a1) * G1 (v0, v1, a0, a1)) else 0
            · rw [Finset.sum_comm]
              have hswap_a1 : ∀ x1 : Fin r,
                  ∑ x0 : Fin r, ∑ a1 : Fin k → Fin r,
                    (if a1 i0 = ⟨0, hr⟩ ∧ a1 i1 = ⟨0, hr⟩ then
                      RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                        conjIf (par ωv ω) (F i (coord (k - 2) (Function.update (Function.update a0 i1 x1) i0 x0) a1 ω) (vcoord v0 v1 ωv)))
                    else 0) =
                  ∑ a1 : Fin k → Fin r, ∑ x0 : Fin r,
                    (if a1 i0 = ⟨0, hr⟩ ∧ a1 i1 = ⟨0, hr⟩ then
                      RCLike.re (∏ i ∈ active (k - 2), ∏ ωv : Bool, ∏ ω ∈ Corners (k - 2),
                        conjIf (par ωv ω) (F i (coord (k - 2) (Function.update (Function.update a0 i1 x1) i0 x0) a1 ω) (vcoord v0 v1 ωv)))
                    else 0) := fun _ => Finset.sum_comm
              simp_rw [hswap_a1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              split_ifs with ha1
              · rw [Finset.sum_mul_sum, map_sum]
                refine Finset.sum_congr rfl fun x1 _ => ?_
                rw [map_sum]
                refine Finset.sum_congr rfl fun x0 _ => ?_
                congr 1
                rw [hact_end, Finset.prod_pair hi01]
                congr 1
                · refine Finset.prod_congr rfl fun ωv _ => Finset.prod_congr rfl fun ω _ => ?_
                  congr 1; refine hF_indep i0 _ _ _ fun j hj => ?_
                  dsimp only [coord]
                  split_ifs <;> simp [Function.update_of_ne hj]
                · refine Finset.prod_congr rfl fun ωv _ => Finset.prod_congr rfl fun ω _ => ?_
                  congr 1; refine hF_indep i1 _ _ _ fun j hj => ?_
                  dsimp only [coord]
                  split_ifs
                  · rfl
                  · by_cases hj0 : j = i0
                    · subst hj0; simp [Function.update_self]
                    · simp [Function.update_of_ne hj0, Function.update_of_ne hj]
              · simp
            · refine Finset.sum_congr rfl fun a1 _ => ?_
              split_ifs <;> simp
          · simp [ha00]
        · simp [ha01]
      rw [hfactor_sum, ← mul_assoc]
      congr 1
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      rw [pow_add]; field_simp
    -- Identify ∑ p ∈ Bset, ‖G0 p‖^2 = r^(2*k) * finiteCubeBoxPow F0cube
    -- and ∑ p ∈ Bset, ‖G1 p‖^2 = r^(2*k) * finiteCubeBoxPow F1cube
    have hG0_norm : ∑ p ∈ Bset, ‖G0 p‖ ^ 2 = (r : ℝ) ^ (2 * k) * finiteCubeBoxPow F0cube := by
      rw [finiteCubeBoxPow_eq_avg_norm_sq hr i1 F0cube, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : (r : ℝ) ^ (2 * k) ≠ 0), one_mul]
      let B0set : Finset ((Fin k → Fin r) × (Fin k → Fin r)) :=
        Finset.univ.filter (fun q => q.1 i1 = ⟨0, hr⟩ ∧ q.2 i1 = ⟨0, hr⟩)
      have hrhs : ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
            (if a0 i1 = ⟨0, hr⟩ ∧ a1 i1 = ⟨0, hr⟩ then
              ‖∑ x : Fin r, ∏ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ω i1 = false),
                conjIf (boolParity ω)
                  (F0cube (fun j => if j = i1 then x else if ω j then a1 j else a0 j))‖ ^ 2
            else 0) =
          ∑ q ∈ B0set,
            ‖∑ x : Fin r, ∏ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ω i1 = false),
              conjIf (boolParity ω)
                (F0cube (fun j => if j = i1 then x else if ω j then q.2 j else q.1 j))‖ ^ 2 := by
        simp [B0set, Finset.sum_filter, Fintype.sum_prod_type]
      rw [hrhs]
      refine Finset.sum_nbij
        (fun p => (Function.update p.2.2.1 i0 p.1, Function.update p.2.2.2 i0 p.2.1))
        ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, h0, h1, h2, h3⟩
        simp [B0set, Function.update_of_ne hi01.symm, h1, h3]
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨v0, v1, a0, a1⟩
        rcases p2 with ⟨v0', v1', a0', a1'⟩
        rcases Finset.mem_filter.mp hp1 with ⟨_, h10, _, h12, _⟩
        rcases Finset.mem_filter.mp hp2 with ⟨_, h20, _, h22, _⟩
        dsimp only at h10 h12 h20 h22
        simp only [Prod.mk.injEq] at heq
        have hv0 : v0 = v0' := by have := congrFun heq.1 i0; simpa [Function.update_self] using this
        have hv1 : v1 = v1' := by have := congrFun heq.2 i0; simpa [Function.update_self] using this
        have ha0 : a0 = a0' := by
          funext j; by_cases hj : j = i0
          · rw [hj, h10, h20]
          · have := congrFun heq.1 j; simpa [Function.update_of_ne hj] using this
        have ha1 : a1 = a1' := by
          funext j; by_cases hj : j = i0
          · rw [hj, h12, h22]
          · have := congrFun heq.2 j; simpa [Function.update_of_ne hj] using this
        subst hv0; subst hv1; subst ha0; subst ha1; rfl
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, hq1, hq2⟩
        refine ⟨(q.1 i0, q.2 i0, Function.update q.1 i0 ⟨0, hr⟩, Function.update q.2 i0 ⟨0, hr⟩), ?_, ?_⟩
        · simp [Bset, Function.update_self, Function.update_of_ne hi01.symm, hq1, hq2]
        · ext j
          · by_cases hj : j = i0 <;> simp [hj, Function.update_self, Function.update_of_ne]
          · by_cases hj : j = i0 <;> simp [hj, Function.update_self, Function.update_of_ne]
      · intro p hp
        rcases p with ⟨v0, v1, a0, a1⟩
        congr 2
        refine Finset.sum_congr rfl fun x1 _ => ?_
        -- Reindex `Bool × Corners (k - 2)` to `{ω : Fin k → Bool | ω i1 = false}`
        rw [← Finset.prod_product']
        refine Finset.prod_nbij (fun q : Bool × (Fin k → Bool) => Function.update q.2 i0 q.1) ?_ ?_ ?_ ?_
        · intro q hq
          have hω := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          simp [Function.update_of_ne hi01.symm, hω i1 (by simp [i1])]
        · intro q1 hq1 q2 hq2 heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq1).2).2 i0 (by simp [i0])
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq2).2).2 i0 (by simp [i0])
          have hb : q1.1 = q2.1 := by have := congrFun heq i0; simpa [Function.update_self] using this
          have hω : q1.2 = q2.2 := by
            ext j; by_cases hj : j = i0
            · rw [hj, h1, h2]
            · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
          cases q1; cases q2; simp only at hb hω; subst hb; subst hω; rfl
        · intro ω hω
          have hω1 : ω i1 = false := (Finset.mem_filter.mp hω).2
          refine ⟨(ω i0, Function.update ω i0 false), ?_, ?_⟩
          · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Corners, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj
            by_cases hj0 : j = i0
            · subst hj0; simp [Function.update_self]
            · have hj1 : j = i1 := by
                ext; simp only [Fin.ext_iff, i0, i1] at hj0 ⊢; omega
              subst hj1; rw [Function.update_of_ne hi01.symm, hω1]
          · ext j; by_cases hj : j = i0
            · subst hj; simp [Function.update_self]
            · simp [Function.update_of_ne hj]
        · intro q hq
          have hq0 : q.2 i0 = false := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2 i0 (by simp [i0])
          have hpar_eq : par q.1 q.2 = boolParity (Function.update q.2 i0 q.1) := by
            cases hb : q.1
            · have hupd : Function.update q.2 i0 false = q.2 := by
                ext j; by_cases hj : j = i0
                · subst hj; simp [Function.update_self, hq0]
                · simp [Function.update_of_ne hj]
              simp [par, hupd]
            · rw [boolParity_update_true q.2 i0 hq0]
              dsimp only [par]
              cases boolParity q.2 <;> rfl
          rw [hpar_eq]
          congr 1
          dsimp only [F0cube]
          have hv_eq : vcoord v0 v1 q.1 =
              (if i0 = i1 then x1 else if Function.update q.2 i0 q.1 i0 = true then
                Function.update a1 i0 v1 i0 else Function.update a0 i0 v0 i0) := by
            simp only [hi01, ite_false, Function.update_self, vcoord]
          rw [hv_eq]
          refine hF_indep i0 _ _ _ fun j hj => ?_
          have hj_ne0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          simp only [hj_ne0, if_false]
          by_cases hj1 : j = i1
          · subst hj1
            have hq1 : q.2 i1 = false := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2 i1 (by simp [i1])
            simp [coord, i1, Function.update_self]
          · have hj_ge2 : 2 ≤ j.1 ∧ j.1 < k - 2 + 2 := by
              have : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
              omega
            simp only [hj1, if_false, coord, hj_ge2, true_and, Function.update_of_ne hj,
              Function.update_of_ne hj1]
    have hG1_norm : ∑ p ∈ Bset, ‖G1 p‖ ^ 2 = (r : ℝ) ^ (2 * k) * finiteCubeBoxPow F1cube := by
      rw [finiteCubeBoxPow_eq_avg_norm_sq hr i0 F1cube, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : (r : ℝ) ^ (2 * k) ≠ 0), one_mul]
      let B1set : Finset ((Fin k → Fin r) × (Fin k → Fin r)) :=
        Finset.univ.filter (fun q => q.1 i0 = ⟨0, hr⟩ ∧ q.2 i0 = ⟨0, hr⟩)
      have hrhs : ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
            (if a0 i0 = ⟨0, hr⟩ ∧ a1 i0 = ⟨0, hr⟩ then
              ‖∑ x : Fin r, ∏ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ω i0 = false),
                conjIf (boolParity ω)
                  (F1cube (fun j => if j = i0 then x else if ω j then a1 j else a0 j))‖ ^ 2
            else 0) =
          ∑ q ∈ B1set,
            ‖∑ x : Fin r, ∏ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ω i0 = false),
              conjIf (boolParity ω)
                (F1cube (fun j => if j = i0 then x else if ω j then q.2 j else q.1 j))‖ ^ 2 := by
        simp [B1set, Finset.sum_filter, Fintype.sum_prod_type]
      rw [hrhs]
      refine Finset.sum_nbij
        (fun p => (Function.update p.2.2.1 i1 p.1, Function.update p.2.2.2 i1 p.2.1))
        ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, h0, h1, h2, h3⟩
        simp [B1set, Function.update_of_ne hi01, h0, h2]
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨v0, v1, a0, a1⟩
        rcases p2 with ⟨v0', v1', a0', a1'⟩
        rcases Finset.mem_filter.mp hp1 with ⟨_, _, h11, _, h13⟩
        rcases Finset.mem_filter.mp hp2 with ⟨_, _, h21, _, h23⟩
        dsimp only at h11 h13 h21 h23
        simp only [Prod.mk.injEq] at heq
        have hv0 : v0 = v0' := by have := congrFun heq.1 i1; simpa [Function.update_self] using this
        have hv1 : v1 = v1' := by have := congrFun heq.2 i1; simpa [Function.update_self] using this
        have ha0 : a0 = a0' := by
          funext j; by_cases hj : j = i1
          · rw [hj, h11, h21]
          · have := congrFun heq.1 j; simpa [Function.update_of_ne hj] using this
        have ha1 : a1 = a1' := by
          funext j; by_cases hj : j = i1
          · rw [hj, h13, h23]
          · have := congrFun heq.2 j; simpa [Function.update_of_ne hj] using this
        subst hv0; subst hv1; subst ha0; subst ha1; rfl
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, hq0, hq2⟩
        refine ⟨(q.1 i1, q.2 i1, Function.update q.1 i1 ⟨0, hr⟩, Function.update q.2 i1 ⟨0, hr⟩), ?_, ?_⟩
        · simp [Bset, Function.update_self, Function.update_of_ne hi01, hq0, hq2]
        · ext j
          · by_cases hj : j = i1 <;> simp [hj, Function.update_self, Function.update_of_ne]
          · by_cases hj : j = i1 <;> simp [hj, Function.update_self, Function.update_of_ne]
      · intro p hp
        rcases p with ⟨v0, v1, a0, a1⟩
        congr 2
        refine Finset.sum_congr rfl fun x0 _ => ?_
        rw [← Finset.prod_product']
        refine Finset.prod_nbij (fun q : Bool × (Fin k → Bool) => Function.update q.2 i1 q.1) ?_ ?_ ?_ ?_
        · intro q hq
          have hω := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          simp [Function.update_of_ne hi01, hω i0 (by simp [i0])]
        · intro q1 hq1 q2 hq2 heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq1).2).2 i1 (by simp [i1])
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq2).2).2 i1 (by simp [i1])
          have hb : q1.1 = q2.1 := by have := congrFun heq i1; simpa [Function.update_self] using this
          have hω : q1.2 = q2.2 := by
            ext j; by_cases hj : j = i1
            · rw [hj, h1, h2]
            · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
          cases q1; cases q2; simp only at hb hω; subst hb; subst hω; rfl
        · intro ω hω
          have hω0 : ω i0 = false := (Finset.mem_filter.mp hω).2
          refine ⟨(ω i1, Function.update ω i1 false), ?_, ?_⟩
          · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Corners, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj
            by_cases hj1 : j = i1
            · subst hj1; simp [Function.update_self]
            · have hj0 : j = i0 := by
                ext; simp only [Fin.ext_iff, i0, i1] at hj1 ⊢; omega
              subst hj0; rw [Function.update_of_ne hi01, hω0]
          · ext j; by_cases hj : j = i1
            · subst hj; simp [Function.update_self]
            · simp [Function.update_of_ne hj]
        · intro q hq
          have hq1 : q.2 i1 = false := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2 i1 (by simp [i1])
          have hpar_eq : par q.1 q.2 = boolParity (Function.update q.2 i1 q.1) := by
            cases hb : q.1
            · have hupd : Function.update q.2 i1 false = q.2 := by
                ext j; by_cases hj : j = i1
                · subst hj; simp [Function.update_self, hq1]
                · simp [Function.update_of_ne hj]
              simp [par, hupd]
            · rw [boolParity_update_true q.2 i1 hq1]
              dsimp only [par]
              cases boolParity q.2 <;> rfl
          rw [hpar_eq]
          congr 1
          dsimp only [F1cube]
          have hv_eq : vcoord v0 v1 q.1 =
              (if i1 = i0 then x0 else if Function.update q.2 i1 q.1 i1 = true then
                Function.update a1 i1 v1 i1 else Function.update a0 i1 v0 i1) := by
            simp only [hi01.symm, ite_false, Function.update_self, vcoord]
          rw [hv_eq]
          refine hF_indep i1 _ _ _ fun j hj => ?_
          have hj_ne1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
          simp only [hj_ne1, if_false]
          by_cases hj0 : j = i0
          · subst hj0
            simp [coord, i0, Function.update_self]
          · have hj_ge2 : 2 ≤ j.1 ∧ j.1 < k - 2 + 2 := by
              have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              omega
            simp only [hj0, if_false, coord, hj_ge2, true_and, Function.update_of_ne hj,
              Function.update_of_ne hj0]
    rw [hstage_end_eq]
    have hre_le : |RCLike.re (∑ p ∈ Bset, G0 p * G1 p)| ≤ ‖∑ p ∈ Bset, G0 p * G1 p‖ :=
      RCLike.abs_re_le_norm _
    have hcs := finset_cauchy_schwarz_complex Bset G0 G1
    calc (((r : ℝ) ^ (2 * k))⁻¹ * RCLike.re (∑ p ∈ Bset, G0 p * G1 p)) ^ 2
        = ((r : ℝ) ^ (2 * k))⁻¹ ^ 2 * |RCLike.re (∑ p ∈ Bset, G0 p * G1 p)| ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ ((r : ℝ) ^ (2 * k))⁻¹ ^ 2 * ‖∑ p ∈ Bset, G0 p * G1 p‖ ^ 2 := by gcongr
      _ ≤ ((r : ℝ) ^ (2 * k))⁻¹ ^ 2 * ((∑ p ∈ Bset, ‖G0 p‖ ^ 2) * (∑ p ∈ Bset, ‖G1 p‖ ^ 2)) := by gcongr
      _ = ((r : ℝ) ^ (2 * k))⁻¹ ^ 2 * (((r : ℝ) ^ (2 * k) * finiteCubeBoxPow F0cube) *
            ((r : ℝ) ^ (2 * k) * finiteCubeBoxPow F1cube)) := by rw [hG0_norm, hG1_norm]
      _ = finiteCubeBoxPow F0cube * finiteCubeBoxPow F1cube := by
          have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
          field_simp
  -- Combine hstep1, hpow_chain (k - 2), and hfinal
  have hE0_pow : E0 ^ (2 ^ (k - 1)) ≤ finiteCubeBoxPow F0cube * finiteCubeBoxPow F1cube := by
    have h1 := hpow_chain (k - 2) le_rfl
    have hsq : (E0 ^ (2 ^ (k - 2))) ^ 2 ≤ (stageAvg (k - 2)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hE0_nn _) h1 2
    have hpow_eq : (E0 ^ (2 ^ (k - 2))) ^ 2 = E0 ^ (2 ^ (k - 1)) := by
      rw [← pow_mul, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
    rw [hpow_eq] at hsq
    exact hsq.trans hfinal
  have hsqrt_E0 : Real.sqrt E0 ≤
      (finiteCubeBoxPow F0cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) *
      (finiteCubeBoxPow F1cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) := by
    rw [Real.sqrt_eq_rpow]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg hE0_nn _) hE0_pow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ k))
    rw [Real.mul_rpow hF0_nn hF1_nn] at hrpow
    have hpow_lhs : (E0 ^ (2 ^ (k - 1))) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) = E0 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hE0_nn]
      congr 1
      have h2eq : ((2 ^ (k - 1) : ℕ) : ℝ) * 2 = (2 : ℝ) ^ k := by
        push_cast
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      field_simp
      linarith
    rwa [hpow_lhs] at hrpow
  calc ‖((r : ℂ) ^ (k + 1))⁻¹ *
        ∑ a : Fin k → Fin r, ∑ v : Fin r, D a * ∏ i : Fin k, F i a v‖
      ≤ Real.sqrt (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖D a‖ ^ 2) * Real.sqrt E0 := hstep1
    _ ≤ Real.sqrt (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖D a‖ ^ 2) *
        ((finiteCubeBoxPow F0cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) *
          (finiteCubeBoxPow F1cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k))) := by gcongr
    _ = Real.sqrt (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖D a‖ ^ 2) *
        (finiteCubeBoxPow F0cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) *
        (finiteCubeBoxPow F1cube) ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) := by ring

/-! ### Helper lemmas for `autoPow`, `shiftEquiv`, and `iteratedMulDiff` -/

private lemma foldl_trans_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    ∀ (n : ℕ) (e : X ≃ᵐ X) (x : X),
      ((List.replicate n T).foldl MeasurableEquiv.trans e) x = T^[n] (e x)
  | 0, _, _ => rfl
  | n + 1, e, x => by
    simp only [List.replicate_succ, List.foldl_cons]
    rw [foldl_trans_apply T n (e.trans T) x, MeasurableEquiv.trans_apply,
      Function.iterate_succ_apply]

private lemma autoPow_ofNat {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    autoPow T (n : ℤ) x = T^[n] x := by
  change ((List.replicate n T).foldl MeasurableEquiv.trans (MeasurableEquiv.refl X)) x = T^[n] x
  rw [foldl_trans_apply, MeasurableEquiv.refl_apply]

private lemma autoPow_negSucc {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    autoPow T (Int.negSucc n) x = T.symm^[n + 1] x := by
  change ((List.replicate (n + 1) T.symm).foldl MeasurableEquiv.trans
    (MeasurableEquiv.refl X)) x = T.symm^[n + 1] x
  rw [foldl_trans_apply, MeasurableEquiv.refl_apply]

private lemma autoPow_zero {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    autoPow T 0 x = x := by
  simpa using autoPow_ofNat T 0 x

private lemma autoPow_succ {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (a : ℤ) (x : X) :
    autoPow T (a + 1) x = T (autoPow T a x) := by
  cases a with
  | ofNat n =>
    have h : Int.ofNat n + 1 = ((n + 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [h, autoPow_ofNat]
    change T^[n + 1] x = T (autoPow T (n : ℤ) x)
    rw [autoPow_ofNat, Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero =>
      have h : Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) := by omega
      rw [h, autoPow_ofNat, autoPow_negSucc]
      simp
    | succ m =>
      have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h, autoPow_negSucc, autoPow_negSucc]
      conv_rhs => rw [Function.iterate_succ_apply']
      rw [MeasurableEquiv.apply_symm_apply]

private lemma autoPow_pred {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (a : ℤ) (x : X) :
    autoPow T (a - 1) x = T.symm (autoPow T a x) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      have h : Int.ofNat 0 - 1 = Int.negSucc 0 := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h, autoPow_negSucc]
      change T.symm^[1] x = T.symm (autoPow T ((0 : ℕ) : ℤ) x)
      rw [autoPow_ofNat]
      simp
    | succ m =>
      have h : Int.ofNat (m + 1) - 1 = ((m : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h, autoPow_ofNat]
      change T^[m] x = T.symm (autoPow T ((m + 1 : ℕ) : ℤ) x)
      rw [autoPow_ofNat, Function.iterate_succ_apply', MeasurableEquiv.symm_apply_apply]
  | negSucc n =>
    have h : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [h, autoPow_negSucc, autoPow_negSucc, Function.iterate_succ_apply']

private lemma autoPow_add {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (a b : ℤ) (x : X) :
    autoPow T (a + b) x = autoPow T a (autoPow T b x) := by
  refine Int.induction_on (motive := fun a => ∀ b x, autoPow T (a + b) x = autoPow T a (autoPow T b x))
    a ?_ ?_ ?_ b x
  · intro b x; rw [zero_add, autoPow_zero]
  · intro n ih b x
    have h1 : ((n : ℤ) + 1) + b = ((n : ℤ) + b) + 1 := by ring
    rw [h1, autoPow_succ, ih, ← autoPow_succ]
  · intro n ih b x
    have h1 : (-(n : ℤ) - 1) + b = (-(n : ℤ) + b) - 1 := by ring
    rw [h1, autoPow_pred, ih, ← autoPow_pred]

private lemma comm_symm_left {X : Type*} [MeasurableSpace X] {T S : X ≃ᵐ X}
    (h : ∀ x, T (S x) = S (T x)) (x : X) : T.symm (S x) = S (T.symm x) := by
  apply T.injective
  rw [T.apply_symm_apply, h, T.apply_symm_apply]

private lemma comm_symm_both {X : Type*} [MeasurableSpace X] {T S : X ≃ᵐ X}
    (h : ∀ x, T (S x) = S (T x)) (x : X) : T.symm (S.symm x) = S.symm (T.symm x) :=
  comm_symm_left (fun y => (comm_symm_left (fun z => (h z).symm) y).symm) x

private lemma autoPow_comm_map {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (f : X → X)
    (hf : ∀ x, T (f x) = f (T x)) (hfs : ∀ x, T.symm (f x) = f (T.symm x))
    (a : ℤ) (x : X) : autoPow T a (f x) = f (autoPow T a x) := by
  refine Int.induction_on (motive := fun a => ∀ x, autoPow T a (f x) = f (autoPow T a x))
    a ?_ ?_ ?_ x
  · intro x; rw [autoPow_zero, autoPow_zero]
  · intro n ih x; rw [autoPow_succ, ih, hf, ← autoPow_succ]
  · intro n ih x; rw [autoPow_pred, ih, hfs, ← autoPow_pred]

private lemma autoPow_comm {X : Type*} [MeasurableSpace X] (T S : X ≃ᵐ X)
    (h : ∀ x, T (S x) = S (T x)) (a b : ℤ) (x : X) :
    autoPow T a (autoPow S b x) = autoPow S b (autoPow T a x) := by
  have hTS : ∀ y, autoPow T a (S y) = S (autoPow T a y) :=
    autoPow_comm_map T S h (comm_symm_left h) a
  have hST : ∀ y, S (autoPow T a y) = autoPow T a (S y) := fun y => (hTS y).symm
  have hSsT : ∀ y, S.symm (autoPow T a y) = autoPow T a (S.symm y) :=
    comm_symm_left hST
  exact (autoPow_comm_map S (autoPow T a) hST hSsT b x).symm

private lemma autoPow_symm_trans {X : Type*} [MeasurableSpace X] (T S : X ≃ᵐ X)
    (h : ∀ x, T (S x) = S (T x)) (a : ℤ) (x : X) :
    autoPow (S.symm.trans T) a x = autoPow T a (autoPow S (-a) x) := by
  refine Int.induction_on
    (motive := fun a => ∀ x, autoPow (S.symm.trans T) a x = autoPow T a (autoPow S (-a) x))
    a ?_ ?_ ?_ x
  · intro x; simp [autoPow_zero]
  · intro n ih x
    rw [autoPow_succ, ih, MeasurableEquiv.trans_apply]
    have hTs : ∀ y, S.symm (autoPow T (n : ℤ) y) = autoPow T (n : ℤ) (S.symm y) := by
      intro y
      exact (autoPow_comm_map T S.symm (fun z => (comm_symm_left (fun w => (h w).symm) z).symm)
        (comm_symm_both h) (n : ℤ) y).symm
    rw [hTs, ← autoPow_succ, ← autoPow_pred]
    congr 2; ring
  · intro n ih x
    rw [autoPow_pred, ih]
    have hsymm : (S.symm.trans T).symm (autoPow T (-(n : ℤ)) (autoPow S (-(-(n : ℤ))) x)) =
        S (T.symm (autoPow T (-(n : ℤ)) (autoPow S (-(-(n : ℤ))) x))) := rfl
    rw [hsymm]
    have hTs : ∀ y, S (T.symm y) = T.symm (S y) := fun y => (comm_symm_left h y).symm
    have hSt : ∀ y, S (autoPow T (-(n : ℤ)) y) = autoPow T (-(n : ℤ)) (S y) := fun y =>
      (autoPow_comm_map T S h (comm_symm_left h) (-(n : ℤ)) y).symm
    rw [hTs, hSt, ← autoPow_pred, ← autoPow_succ]
    congr 2; ring

private lemma measurePreserving_symm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) : MeasurePreserving T.symm μ μ := by
  refine ⟨T.symm.measurable, ?_⟩
  calc Measure.map T.symm μ = Measure.map T.symm (Measure.map T μ) := by rw [hT.map_eq]
    _ = Measure.map (T.symm ∘ T) μ := by rw [Measure.map_map T.symm.measurable T.measurable]
    _ = Measure.map id μ := by congr 1; funext x; exact T.symm_apply_apply x
    _ = μ := Measure.map_id

private lemma measurePreserving_foldl_trans {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) :
    ∀ (n : ℕ) (e : X ≃ᵐ X), MeasurePreserving e μ μ →
      MeasurePreserving ⇑((List.replicate n T).foldl MeasurableEquiv.trans e) μ μ
  | 0, _, he => he
  | n + 1, e, he => by
    simp only [List.replicate_succ, List.foldl_cons]
    refine measurePreserving_foldl_trans hT n (e.trans T) ?_
    simpa only [MeasurableEquiv.coe_trans] using hT.comp he

private lemma measurePreserving_autoPow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (h : ℤ) :
    MeasurePreserving (autoPow T h) μ μ := by
  cases h with
  | ofNat n =>
    exact measurePreserving_foldl_trans hT n (MeasurableEquiv.refl X) (MeasurePreserving.id μ)
  | negSucc n =>
    exact measurePreserving_foldl_trans (measurePreserving_symm hT) (n + 1)
      (MeasurableEquiv.refl X) (MeasurePreserving.id μ)

/-- Combined shift automorphism `D_0^{h_0} ∘ ⋯ ∘ D_{k-1}^{h_{k-1}}`. -/
private def shiftEquiv {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ}, (Fin k → X ≃ᵐ X) → (Fin k → ℤ) → (X ≃ᵐ X)
  | 0, _, _ => MeasurableEquiv.refl X
  | _ + 1, Ds, h =>
      (shiftEquiv (fun j => Ds j.succ) (fun j => h j.succ)).trans (autoPow (Ds 0) (h 0))

private lemma measurePreserving_shiftEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X} :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X), (∀ j, MeasurePreserving (Ds j) μ μ) →
      ∀ (h : Fin k → ℤ), MeasurePreserving (shiftEquiv Ds h) μ μ
  | 0, _, _, _ => MeasurePreserving.id μ
  | _ + 1, Ds, hmp, h => by
    simp only [shiftEquiv]
    have h1 := measurePreserving_shiftEquiv (fun j => Ds j.succ) (fun j => hmp j.succ)
      (fun j => h j.succ)
    have h2 := measurePreserving_autoPow (hmp 0) (h 0)
    simpa only [MeasurableEquiv.coe_trans] using h2.comp h1

private lemma autoPow_shiftEquiv_comm {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X), (∀ j x, T (Ds j x) = Ds j (T x)) →
      ∀ (c : ℤ) (h : Fin k → ℤ) (x : X),
        autoPow T c (shiftEquiv Ds h x) = shiftEquiv Ds h (autoPow T c x)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, Ds, hcomm, c, h, x => by
    simp only [shiftEquiv, MeasurableEquiv.trans_apply]
    rw [autoPow_comm T (Ds 0) (hcomm 0), autoPow_shiftEquiv_comm T _ (fun j => hcomm j.succ)]

private lemma shiftEquiv_add {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X), (∀ i j x, Ds i (Ds j x) = Ds j (Ds i x)) →
      ∀ (a b : Fin k → ℤ) (x : X),
        shiftEquiv Ds (fun j => a j + b j) x = shiftEquiv Ds a (shiftEquiv Ds b x)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, Ds, hcomm, a, b, x => by
    simp only [shiftEquiv, MeasurableEquiv.trans_apply]
    rw [shiftEquiv_add (fun j => Ds j.succ) (fun i j => hcomm i.succ j.succ),
      autoPow_add, autoPow_shiftEquiv_comm (Ds 0) (fun j => Ds j.succ) (fun j => hcomm 0 j.succ)]

private lemma shiftEquiv_zero {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (x : X), shiftEquiv Ds (fun _ => 0) x = x
  | 0, _, _ => rfl
  | _ + 1, Ds, x => by
    simp only [shiftEquiv, MeasurableEquiv.trans_apply, autoPow_zero]
    exact shiftEquiv_zero (fun j => Ds j.succ) x

private lemma commuting_boxDirs {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (T : Fin k → X ≃ᵐ X) (hT : CommutingAutomorphisms μ T) (i : Fin k) :
    CommutingAutomorphisms μ (boxDirs T i) := by
  refine ⟨fun j => ?_, fun j1 j2 x => ?_⟩
  · unfold boxDirs
    split_ifs
    · exact hT.measurePreserving i
    · have h1 := hT.measurePreserving i
      have h2 := measurePreserving_symm (hT.measurePreserving j)
      simpa only [MeasurableEquiv.coe_trans] using h1.comp h2
  · unfold boxDirs
    have hc := hT.commute
    split_ifs with h1 h2
    · rfl
    · simp only [MeasurableEquiv.trans_apply]
      rw [← comm_symm_left (fun y => hc j2 i y)]
    · simp only [MeasurableEquiv.trans_apply]
      rw [comm_symm_left (fun y => hc j1 i y)]
    · simp only [MeasurableEquiv.trans_apply]
      rw [comm_symm_left (fun y => hc j1 i y),
        comm_symm_left (fun y => hc j2 i y),
        comm_symm_both (fun y => hc j1 j2 y)]

private lemma shiftEquiv_boxDirs_eq {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (T : Fin k → X ≃ᵐ X), (∀ a b x, T a (T b x) = T b (T a x)) →
      ∀ (i : Fin k) (e : Fin k → ℤ) (x : X),
        shiftEquiv (boxDirs T i) e x =
          autoPow (T i) (∑ j : Fin k, e j)
            (shiftEquiv T (fun j => if j = i then 0 else -(e j)) x)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | k + 1, T, hcomm, i, e, x => by
    simp only [shiftEquiv, MeasurableEquiv.trans_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ i
    · -- i = 0
      have htail : ∀ (Ds : Fin k → X ≃ᵐ X) (e' : Fin k → ℤ) (y : X),
          (∀ j : Fin k, Ds j = (T j.succ).symm.trans (T 0)) →
          shiftEquiv Ds e' y =
            autoPow (T 0) (∑ j : Fin k, e' j) (shiftEquiv (fun j => T j.succ) (fun j => -(e' j)) y) := by
        intro Ds e' y hDs
        have hstep : ∀ {m : ℕ} (U : X ≃ᵐ X) (V : Fin m → X ≃ᵐ X),
            (∀ a b z, V a (V b z) = V b (V a z)) → (∀ a z, U (V a z) = V a (U z)) →
            ∀ (c : Fin m → ℤ) (z : X),
              shiftEquiv (fun j => (V j).symm.trans U) c z =
                autoPow U (∑ j : Fin m, c j) (shiftEquiv V (fun j => -(c j)) z) := by
          intro m
          induction m with
          | zero => intro U V _ _ c z; simp [shiftEquiv, autoPow_zero]
          | succ m ih =>
            intro U V hV hUV c z
            simp only [shiftEquiv, MeasurableEquiv.trans_apply, Fin.sum_univ_succ]
            rw [ih U (fun j => V j.succ) (fun a b => hV a.succ b.succ) (fun a => hUV a.succ)]
            rw [autoPow_symm_trans U (V 0) (hUV 0)]
            rw [autoPow_comm (V 0) U (fun w => (hUV 0 w).symm)]
            rw [← autoPow_add]
        have hDs_eq : Ds = fun j => (T j.succ).symm.trans (T 0) := funext hDs
        rw [hDs_eq]
        exact hstep (T 0) (fun j => T j.succ) (fun a b => hcomm a.succ b.succ)
          (fun a => hcomm 0 a.succ) e' y
      have hsub : (fun j : Fin k => boxDirs T 0 j.succ) =
          fun j : Fin k => (T j.succ).symm.trans (T 0) := by
        funext j; simp [boxDirs, Fin.succ_ne_zero]
      rw [htail _ (fun j => e j.succ) x (fun j => by simp [boxDirs, Fin.succ_ne_zero])]
      have h0 : boxDirs T 0 0 = T 0 := by simp [boxDirs]
      rw [h0, ← autoPow_add]
      have hcond : (fun j : Fin k => if j.succ = (0 : Fin (k + 1)) then (0 : ℤ) else -(e j.succ)) =
          fun j : Fin k => -(e j.succ) := by
        funext j; simp [Fin.succ_ne_zero]
      simp only [ite_true, autoPow_zero, hcond]
    · -- i = i'.succ
      intro i'
      have hsub : (fun j : Fin k => boxDirs T i'.succ j.succ) = boxDirs (fun j => T j.succ) i' := by
        funext j; simp [boxDirs, Fin.succ_inj]
      rw [hsub, shiftEquiv_boxDirs_eq (fun j => T j.succ) (fun a b => hcomm a.succ b.succ) i']
      have h0 : boxDirs T i'.succ 0 = (T 0).symm.trans (T i'.succ) := by
        simp [boxDirs, (Fin.succ_ne_zero i').symm]
      rw [h0, autoPow_symm_trans (T i'.succ) (T 0) (hcomm i'.succ 0)]
      rw [autoPow_comm (T 0) (T i'.succ) (hcomm 0 i'.succ), ← autoPow_add]
      have h0ne : ¬((0 : Fin (k + 1)) = i'.succ) := (Fin.succ_ne_zero i').symm
      have hcond : (fun j : Fin k => if j.succ = i'.succ then (0 : ℤ) else -(e j.succ)) =
          fun j : Fin k => if j = i' then 0 else -(e j.succ) := by
        funext j; simp [Fin.succ_inj]
      simp only [h0ne, ite_false, hcond]

private lemma iteratedMulDiff_eq_prod_corners {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X), (∀ i j x, Ds i (Ds j x) = Ds j (Ds i x)) →
      ∀ (h : Fin k → ℤ) (g : X → ℂ) (x : X),
        iteratedMulDiff Ds h g x =
          ∏ ω : Fin k → Bool,
            conjIf (boolParity ω) (g (shiftEquiv Ds (fun j => if ω j then h j else 0) x))
  | 0, Ds, _, h, g, x => by
    simp only [iteratedMulDiff, Fintype.prod_unique, boolParity, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.card_empty, Nat.zero_mod, zero_ne_one, decide_false,
      conjIf_false, shiftEquiv, MeasurableEquiv.refl_apply]
  | k + 1, Ds, hcomm, h, g, x => by
    simp only [iteratedMulDiff, mulDiff]
    rw [iteratedMulDiff_eq_prod_corners (fun j => Ds j.succ) (fun i j => hcomm i.succ j.succ)
        (fun j => h j.succ) g x,
      iteratedMulDiff_eq_prod_corners (fun j => Ds j.succ) (fun i j => hcomm i.succ j.succ)
        (fun j => h j.succ) g (autoPow (Ds 0) (h 0) x)]
    have hsplit : (Finset.univ : Finset (Fin (k + 1) → Bool)) =
        Finset.univ.filter (fun ω : Fin (k + 1) → Bool => ω 0 = false) ∪
        Finset.univ.filter (fun ω : Fin (k + 1) → Bool => ω 0 = true) := by
      ext ω; simp
    have hdisj : Disjoint (Finset.univ.filter (fun ω : Fin (k + 1) → Bool => ω 0 = false))
        (Finset.univ.filter (fun ω : Fin (k + 1) → Bool => ω 0 = true)) := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    symm
    rw [hsplit, Finset.prod_union hdisj, star_prod]
    congr 1
    · refine Finset.prod_nbij (fun ω => fun j : Fin k => ω j.succ) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω1 hω1 ω2 hω2 heq
        have h1 : ω1 0 = false := (Finset.mem_filter.mp hω1).2
        have h2 : ω2 0 = false := (Finset.mem_filter.mp hω2).2
        funext j; refine Fin.cases ?_ ?_ j
        · rw [h1, h2]
        · intro j'; exact congrFun heq j'
      · intro ω' _
        refine ⟨Fin.cons false ω', by simp, by funext j; simp⟩
      · intro ω hω
        have h0 : ω 0 = false := (Finset.mem_filter.mp hω).2
        have hpar : boolParity ω = boolParity (fun j : Fin k => ω j.succ) := by
          unfold boolParity
          have hcard : (Finset.univ.filter (fun j : Fin (k + 1) => ω j = true)).card =
              (Finset.univ.filter (fun j : Fin k => ω j.succ = true)).card := by
            refine Finset.card_bij (fun (j : Fin (k + 1)) hj => j.pred (by
              intro h; rw [h] at hj; simp [h0] at hj)) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hne : j ≠ 0 := by intro h; rw [h] at hj; simp [h0] at hj
              simpa [Fin.succ_pred] using hj
            · intro j1 _ j2 _ heq
              exact Fin.pred_inj.mp heq
            · intro j' hj'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
              exact ⟨j'.succ, by simp [hj'], by simp⟩
          rw [hcard]
        rw [hpar]
        simp only [shiftEquiv, MeasurableEquiv.trans_apply, h0, Bool.false_eq_true, ite_false,
          autoPow_zero]
    · refine Finset.prod_nbij (fun ω => fun j : Fin k => ω j.succ) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω1 hω1 ω2 hω2 heq
        have h1 : ω1 0 = true := (Finset.mem_filter.mp hω1).2
        have h2 : ω2 0 = true := (Finset.mem_filter.mp hω2).2
        funext j; refine Fin.cases ?_ ?_ j
        · rw [h1, h2]
        · intro j'; exact congrFun heq j'
      · intro ω' _
        refine ⟨Fin.cons true ω', by simp, by funext j; simp⟩
      · intro ω hω
        have h0 : ω 0 = true := (Finset.mem_filter.mp hω).2
        have hpar : boolParity ω = !boolParity (fun j : Fin k => ω j.succ) := by
          have hupd : ω = Function.update (Function.update ω 0 false) 0 true := by
            funext j; by_cases hj : j = 0
            · subst hj; simp [h0]
            · simp [Function.update_of_ne hj]
          rw [hupd, boolParity_update_true _ 0 (by simp)]
          congr 1
          unfold boolParity
          have hcard : (Finset.univ.filter (fun j : Fin (k + 1) => Function.update ω 0 false j = true)).card =
              (Finset.univ.filter (fun j : Fin k =>
                Function.update (Function.update ω 0 false) 0 true j.succ = true)).card := by
            refine Finset.card_bij (fun (j : Fin (k + 1)) hj => j.pred (by
              intro h; rw [h] at hj; simp at hj)) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hne : j ≠ 0 := by intro h; rw [h] at hj; simp at hj
              rw [Function.update_of_ne (Fin.succ_ne_zero _), Fin.succ_pred]
              exact hj
            · intro j1 _ j2 _ heq
              exact Fin.pred_inj.mp heq
            · intro j' hj'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
              rw [Function.update_of_ne (Fin.succ_ne_zero j'),
                Function.update_of_ne (Fin.succ_ne_zero j')] at hj'
              exact ⟨j'.succ, by simp [Function.update_of_ne (Fin.succ_ne_zero j'), hj'], by simp⟩
          rw [hcard]
        rw [hpar, ← star_conjIf]
        simp only [shiftEquiv, MeasurableEquiv.trans_apply, h0, ite_true]
        rw [autoPow_shiftEquiv_comm (Ds 0) (fun j => Ds j.succ) (fun j => hcomm 0 j.succ)]

private lemma integrable_finset_sum' {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (integrable_zero X E μ)
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Identification of `gammaBoxPow` with the integral of `finiteCubeBoxPow` along orbits. -/
private theorem gammaBoxPow_eq_integral_finiteCubeBoxPow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (L : ℕ) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    gammaBoxPow μ Ds L g =
      ∫ x, finiteCubeBoxPow (fun a : Fin k → Fin L => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x)) ∂μ := by
  by_cases hL : L = 0
  · subst hL; simp [gammaBoxPow, finiteCubeBoxPow]
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  unfold gammaBoxPow finiteCubeBoxPow
  simp only [hL, ↓reduceIte]
  -- Move integral inside constant, sums, and RCLike.re
  have hint : ∀ (a0 a1 : Fin k → Fin L), Integrable
      (fun x => ∏ ω : Fin k → Bool,
        let pt : Fin k → Fin L := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) μ := by
    intro a0 a1
    refine Integrable.of_bound ?_ 1 ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine Finset.measurable_prod _ fun ω _ => ?_
      split_ifs
      · exact hg_meas.comp (shiftEquiv Ds _).measurable
      · exact continuous_star.measurable.comp (hg_meas.comp (shiftEquiv Ds _).measurable)
    · filter_upwards with x
      rw [norm_prod]
      exact prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun ω _ => by
        split_ifs
        · exact hg_bdd _
        · rw [norm_star]; exact hg_bdd _
  rw [integral_const_mul, integral_finset_sum' _ (fun a0 _ =>
    integrable_finset_sum' _ fun a1 _ =>
      show Integrable (fun x => RCLike.re _) μ from Complex.reCLM.integrable_comp (hint a0 a1))]
  have hterm : ∀ a0 a1 : Fin k → Fin L,
      (∫ x, RCLike.re (∏ ω : Fin k → Bool,
        let pt : Fin k → Fin L := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) ∂μ) =
      RCLike.re (∫ x, iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g x ∂μ) := by
    intro a0 a1
    let S0 := shiftEquiv Ds (fun j => ((a0 j).1 : ℤ))
    have hmp : MeasurePreserving S0 μ μ :=
      measurePreserving_shiftEquiv Ds hD.measurePreserving _
    have hfun : (fun x => ∏ ω : Fin k → Bool,
        let pt : Fin k → Fin L := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) =
      fun x => iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g (S0 x) := by
      funext x
      rw [iteratedMulDiff_eq_prod_corners Ds hD.commute]
      refine Finset.prod_congr rfl fun ω _ => ?_
      rw [conjIf_boolParity_eq]
      congr 2
      dsimp only [S0]
      rw [← shiftEquiv_add Ds hD.commute]
      refine congrArg (fun fn => shiftEquiv Ds fn x) (funext fun j => ?_)
      by_cases hω : ω j = true <;> simp [hω]
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint a0 a1)
    have hre1 : (∫ x, RCLike.re (∏ ω : Fin k → Bool,
        let pt : Fin k → Fin L := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) ∂μ) =
        RCLike.re (∫ x, (∏ ω : Fin k → Bool,
        let pt : Fin k → Fin L := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) ∂μ) := hcomm
    rw [hre1, hfun]
    congr 1
    exact hmp.integral_comp' (g := iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g)
  have hsum_eq : ∑ a0 : Fin k → Fin L, ∫ x, ∑ a1 : Fin k → Fin L,
        RCLike.re (∏ ω : Fin k → Bool,
          let pt : Fin k → Fin L := fun j => if ω j then a1 j else a0 j
          if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
            g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
          else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) ∂μ =
      ∑ a0 : Fin k → Fin L, ∑ a1 : Fin k → Fin L,
        RCLike.re (∫ x, iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g x ∂μ) := by
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [integral_finset_sum' _ (fun a1 _ =>
      show Integrable (fun x => RCLike.re _) μ from Complex.reCLM.integrable_comp (hint a0 a1))]
    refine Finset.sum_congr rfl fun a1 _ => hterm a0 a1
  rw [hsum_eq]
  -- Group `(a0, a1)` by difference `h j = a1 j - a0 j ∈ intCube k L`
  let diff : (Fin k → Fin L) × (Fin k → Fin L) → (Fin k → ℤ) :=
    fun p j => ((p.2 j).1 : ℤ) - ((p.1 j).1 : ℤ)
  have hdiff_mem : ∀ p : (Fin k → Fin L) × (Fin k → Fin L), diff p ∈ intCube k L := by
    intro p
    simp only [intCube, Fintype.mem_piFinset, Finset.mem_Ioo, diff]
    intro j; have h1 := (p.1 j).2; have h2 := (p.2 j).2; omega
  have hpair_sum :
      (∑ a0 : Fin k → Fin L, ∑ a1 : Fin k → Fin L,
        RCLike.re (∫ x, iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g x ∂μ)) =
      ∑ h ∈ intCube k L,
        ((Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) => diff p = h)).card : ℝ) *
          RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to (g := diff) (t := intCube k L) (fun p _ => hdiff_mem p)]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) => diff p = h),
        RCLike.re (∫ x, iteratedMulDiff Ds (fun j => ((p.2 j).1 : ℤ) - ((p.1 j).1 : ℤ)) g x ∂μ) =
        RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
      intro p hp
      have hdh : diff p = h := (Finset.mem_filter.mp hp).2
      rw [← hdh]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hpair_sum]
  -- Count fibers: for `h ∈ intCube k L`, fiber cardinality is `∏ j, (L - (h j).natAbs)` = `L^k * ∏ j, triWeight L (h j)`
  have hcard_1d : ∀ d : ℤ, d ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ) →
      ((Finset.univ.filter (fun q : Fin L × Fin L => ((q.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = d)).card : ℝ) =
        (L : ℝ) * triWeight L d := by
    intro d hd
    simp only [Finset.mem_Ioo] at hd
    have hcount : (Finset.univ.filter (fun q : Fin L × Fin L =>
        ((q.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = d)).card = L - d.natAbs := by
      by_cases hd0 : 0 ≤ d
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
        have hmL : m < L := by omega
        have heq : (Finset.univ.filter (fun q : Fin L × Fin L =>
            ((q.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = (m : ℤ))).card = (Finset.range (L - m)).card := by
          refine Finset.card_bij (fun q _ => q.1.1) ?_ ?_ ?_
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            simp only [Finset.mem_range]; have h2 := q.2.2; omega
          · intro q1 hq1 q2 hq2 heq1
            have h1 := (Finset.mem_filter.mp hq1).2
            have h2 := (Finset.mem_filter.mp hq2).2
            ext
            · exact heq1
            · omega
          · intro u hu
            simp only [Finset.mem_range] at hu
            exact ⟨(⟨u, by omega⟩, ⟨u + m, by omega⟩), by simp, rfl⟩
        rw [heq, Finset.card_range]; simp
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = -(m : ℤ) := ⟨d.natAbs, by omega⟩
        have hmL : m < L := by omega
        have heq : (Finset.univ.filter (fun q : Fin L × Fin L =>
            ((q.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = -(m : ℤ))).card = (Finset.range (L - m)).card := by
          refine Finset.card_bij (fun q _ => q.2.1) ?_ ?_ ?_
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            simp only [Finset.mem_range]; have h1 := q.1.2; omega
          · intro q1 hq1 q2 hq2 heq2
            have h1 := (Finset.mem_filter.mp hq1).2
            have h2 := (Finset.mem_filter.mp hq2).2
            ext
            · omega
            · exact heq2
          · intro u hu
            simp only [Finset.mem_range] at hu
            exact ⟨(⟨u + m, by omega⟩, ⟨u, by omega⟩), by simp, rfl⟩
        rw [heq, Finset.card_range]; simp
    rw [hcount]
    have habs_le : d.natAbs ≤ L := by omega
    rw [Nat.cast_sub habs_le]
    unfold triWeight
    have hcast : (d.natAbs : ℝ) = |(d : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    have h1 : 0 ≤ 1 - |(d : ℝ)| / (L : ℝ) := by
      rw [sub_nonneg, div_le_one hL_rpos, ← hcast]
      exact_mod_cast habs_le
    rw [max_eq_right h1, mul_sub, mul_one, mul_div_cancel₀ _ hL_rpos.ne', hcast]
  have hcard_kd : ∀ h ∈ intCube k L,
      ((Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) => diff p = h)).card : ℝ) =
        (L : ℝ) ^ k * ∏ j : Fin k, triWeight L (h j) := by
    intro h hh
    have hh' : ∀ j : Fin k, h j ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ) := by
      simpa [intCube, Fintype.mem_piFinset] using hh
    have hcard_eq :
        (Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) => diff p = h)).card =
        (Fintype.piFinset (fun j : Fin k =>
          Finset.univ.filter (fun q : Fin L × Fin L => ((q.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = h j))).card := by
      refine Finset.card_bij (fun p _ j => (p.1 j, p.2 j)) ?_ ?_ ?_
      · intro p hp
        have hdh : diff p = h := (Finset.mem_filter.mp hp).2
        simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; exact congrFun hdh j
      · intro p1 _ p2 _ heq
        exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun heq j))
          (funext fun j => congrArg Prod.snd (congrFun heq j))
      · intro f hf
        simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨(fun j => (f j).1, fun j => (f j).2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext j; exact hf j
        · funext j; rfl
    rw [hcard_eq, Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ j : Fin k, ((Finset.univ.filter (fun q : Fin L × Fin L =>
            ((q.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = h j)).card : ℝ)
        = ∏ j : Fin k, ((L : ℝ) * triWeight L (h j)) :=
          Finset.prod_congr rfl fun j _ => hcard_1d (h j) (hh' j)
      _ = (L : ℝ) ^ k * ∏ j : Fin k, triWeight L (h j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfinal_sum :
      ∑ h ∈ intCube k L,
        ((Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) => diff p = h)).card : ℝ) *
          RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) =
      (L : ℝ) ^ k * ∑ h ∈ intCube k L,
        (∏ j : Fin k, triWeight L (h j)) * RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [hcard_kd h hh]; ring
  rw [hfinal_sum]
  have hL_ne : (L : ℝ) ≠ 0 := hL_rpos.ne'
  rw [show 2 * k = k + k by ring, pow_add, mul_inv]
  field_simp

/-- Nonnegativity of `gammaBoxPow` for `1 ≤ k`, from the integrated `finiteCubeBoxPow` identity. -/
theorem gammaBoxPow_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (L : ℕ) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    0 ≤ gammaBoxPow μ Ds L g := by
  rw [gammaBoxPow_eq_integral_finiteCubeBoxPow Ds hD L g hg_meas hg_bdd]
  exact integral_nonneg fun x => finiteCubeBoxPow_nonneg hk _

/-- Elementary Cauchy–Schwarz inequality for integrable functions on a measure space,
via the nonnegativity of `∫ (t f - g)^2`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : X → ℝ) (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => t ^ 2 * (f x) ^ 2 + (-(2 * t) * (f x * g x) + (g x) ^ 2) := by
      funext x; ring
    have h1 : ∫ x, (t ^ 2 * (f x) ^ 2 + (-(2 * t) * (f x * g x) + (g x) ^ 2)) ∂μ =
        t ^ 2 * A + (-(2 * t) * C + B) := by
      have ha1 := integral_add (hf2.const_mul (t ^ 2)) ((hfg.const_mul (-(2 * t))).add hg2)
      have ha2 := integral_add (hfg.const_mul (-(2 * t))) hg2
      dsimp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, integral_const_mul, integral_const_mul]
    rw [hexp, h1] at hnn
    linarith
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hne
      have h1 := hquad ((B + 1) / (2 * C))
      rw [hA0] at h1
      have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    rw [hC0, hA0, Real.sqrt_zero, zero_mul]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hdisc := hquad (C / A)
    have hsq : C ^ 2 ≤ A * B := by
      have h1 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp; ring
      rw [h1] at hdisc
      have h2 : 0 ≤ A * B - C ^ 2 := by
        have := mul_nonneg hdisc hA; rwa [div_mul_cancel₀ _ hA0] at this
      linarith
    have hsqrt : Real.sqrt (C ^ 2) ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hA] at hsqrt
    exact (le_abs_self C).trans hsqrt

/-- Iterated square-root Jensen inequality on a probability space:
`∫ g(x)^(1 / 2^m) dμ ≤ (∫ g(x) dμ)^(1 / 2^m)` for bounded measurable `g ≥ 0`. -/
private lemma integral_rpow_inv_two_pow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] :
    ∀ (m : ℕ) (g : X → ℝ), Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
      ∫ x, (g x) ^ ((1 : ℝ) / ((2 : ℝ) ^ m)) ∂μ ≤ (∫ x, g x ∂μ) ^ ((1 : ℝ) / ((2 : ℝ) ^ m))
  | 0, g, _, _, _ => by simp
  | m + 1, g, hg_meas, hg_nn, ⟨M, hg_bdd⟩ => by
    have hM0 : 0 ≤ M := by
      by_cases hX : Nonempty X
      · exact (hg_nn hX.some).trans (hg_bdd hX.some)
      · have : IsEmpty X := not_nonempty_iff.mp hX
        have h0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
        exact absurd (IsProbabilityMeasure.measure_univ (μ := μ)) (by simp [h0])
    have he1 : (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) = ((1 : ℝ) / ((2 : ℝ) ^ m)) * (1 / 2 : ℝ) := by
      rw [pow_succ]; ring
    have hsq_eq : ∀ x, ((g x) ^ ((1 : ℝ) / ((2 : ℝ) ^ (m + 1)))) ^ 2 =
        (g x) ^ ((1 : ℝ) / ((2 : ℝ) ^ m)) := by
      intro x
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hg_nn x)]
      congr 1; push_cast; rw [pow_succ]; ring
    have hbm : ∀ (e : ℝ), 0 ≤ e → Integrable (fun x => (g x) ^ e) μ := by
      intro e he
      refine Integrable.of_bound (hg_meas.pow_const e).aestronglyMeasurable (M ^ e) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn x) e)]
      exact Real.rpow_le_rpow (hg_nn x) (hg_bdd x) he
    have hint_sq : Integrable (fun x => ((g x) ^ ((1 : ℝ) / ((2 : ℝ) ^ (m + 1)))) ^ 2) μ := by
      simp_rw [hsq_eq]
      exact hbm ((1 : ℝ) / ((2 : ℝ) ^ m)) (by positivity)
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (fun x => (g x) ^ ((1 : ℝ) / ((2 : ℝ) ^ (m + 1)))) (fun _ => (1 : ℝ))
      hint_sq
      (by simp)
      (by simpa using hbm ((1 : ℝ) / ((2 : ℝ) ^ (m + 1))) (by positivity))
    have hprob1 : ∫ _ : X, (1 : ℝ) ^ 2 ∂μ = 1 := by
      have h1 : (fun _ : X => (1 : ℝ) ^ 2) = fun _ => (1 : ℝ) := by funext _; ring
      rw [h1, integral_const, probReal_univ, one_smul]
    simp only [mul_one, hprob1, Real.sqrt_one, hsq_eq] at hcs
    have hih := integral_rpow_inv_two_pow_le (μ := μ) m g hg_meas hg_nn ⟨M, hg_bdd⟩
    have hnn_int : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg_nn
    calc ∫ x, (g x) ^ ((1 : ℝ) / ((2 : ℝ) ^ (m + 1))) ∂μ
        ≤ Real.sqrt (∫ x, (g x) ^ ((1 : ℝ) / ((2 : ℝ) ^ m)) ∂μ) := hcs
      _ ≤ Real.sqrt ((∫ x, g x ∂μ) ^ ((1 : ℝ) / ((2 : ℝ) ^ m))) := Real.sqrt_le_sqrt hih
      _ = (∫ x, g x ∂μ) ^ ((1 : ℝ) / ((2 : ℝ) ^ (m + 1))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn_int, ← he1]

/-- Convolved multiple average with `(k+1)`-fold uniform kernel `b_r^{*(k+1)}` shifted by `c : ℕ`:
`r^{-(k+1)} ∑_{a : Fin k → Fin r, v : Fin r} ∏_i f_i(T_i^{c + v + ∑_j a_j} x)`. -/
def convolvedAvg {X : Type*} [MeasurableSpace X] {k : ℕ} (T : Fin k → X ≃ᵐ X)
    (f : Fin k → X → ℂ) (c r : ℕ) (x : X) : ℂ :=
  if r = 0 then 0
  else
    ((r : ℂ) ^ (k + 1))⁻¹ *
      ∑ a : Fin k → Fin r, ∑ v : Fin r,
        ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x)

/-- **Convolved `L^2` bound (`BE:eq:convolvedbox`, `L4578-L4610`):**
`‖convolvedAvg T f c r‖_{L^2(μ)} ≤ Γ_{1,r} * Γ_{2,r}`. -/
theorem convolved_avg_l2_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 2 ≤ k) (T : Fin k → X ≃ᵐ X)
    (hT : CommutingAutomorphisms μ T) (f : Fin k → X → ℂ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_bdd : ∀ i x, ‖f i x‖ ≤ 1)
    (c r : ℕ) (hr : 1 ≤ r) :
    (∫ x, ‖convolvedAvg T f c r x‖ ^ 2 ∂μ) ≤ twoBoxProd hk μ T f r := by
  have hr0 : r ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let B : X → ℂ := convolvedAvg T f c r
  have hB_meas : Measurable B := by
    have hBeq : B = fun x => ((r : ℂ) ^ (k + 1))⁻¹ *
        ∑ a : Fin k → Fin r, ∑ v : Fin r,
          ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x) := by
      funext x; dsimp only [B, convolvedAvg]; simp [hr0]
    rw [hBeq]
    refine measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun v _ => Finset.measurable_prod _ fun i _ =>
        (hf_meas i).comp (autoPow (T i) _).measurable)
  have hB_bdd : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    dsimp only [B, convolvedAvg]
    simp only [hr0, ↓reduceIte, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hsum_le : ‖∑ a : Fin k → Fin r, ∑ v : Fin r,
        ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x)‖ ≤
        (r : ℝ) ^ (k + 1) := by
      calc ‖∑ a : Fin k → Fin r, ∑ v : Fin r,
            ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x)‖
          ≤ ∑ a : Fin k → Fin r, ‖∑ v : Fin r,
            ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a : Fin k → Fin r, ∑ _v : Fin r, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
            rw [norm_prod]
            exact prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) (fun i _ => hf_bdd i _)
        _ = (r : ℝ) ^ (k + 1) := by
            simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, pow_succ]
    calc ((r : ℝ) ^ (k + 1))⁻¹ * _ ≤ ((r : ℝ) ^ (k + 1))⁻¹ * (r : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let S_a (a : Fin k → Fin r) : X ≃ᵐ X := shiftEquiv T (fun j => -((a j).1 : ℤ))
  have hS_mp : ∀ a, MeasurePreserving (S_a a) μ μ := fun a =>
    measurePreserving_shiftEquiv T hT.measurePreserving _
  -- Define pointwise D_x and F_x for `two_faces_inequality`
  let Dx (x : X) (a : Fin k → Fin r) : ℂ := star (B (S_a a x))
  let Fx (x : X) (i : Fin k) (a : Fin k → Fin r) (v : Fin r) : ℂ :=
    f i (shiftEquiv (boxDirs T i) (Function.update (fun j => ((a j).1 : ℤ)) i (v.1 : ℤ))
      (autoPow (T i) (c : ℤ) x))
  -- Orbit identity linking `T_i^{c+v+∑a} (S_a x)` to `Fx x i a v`
  have horbit : ∀ (x : X) (i : Fin k) (a : Fin k → Fin r) (v : Fin r),
      autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) (S_a a x) =
      shiftEquiv (boxDirs T i) (Function.update (fun j => ((a j).1 : ℤ)) i (v.1 : ℤ))
        (autoPow (T i) (c : ℤ) x) := by
    intro x i a v
    rw [shiftEquiv_boxDirs_eq T hT.commute i]
    have hsum_upd : ∑ j : Fin k, Function.update (fun j => ((a j).1 : ℤ)) i (v.1 : ℤ) j =
        (v.1 : ℤ) + (∑ j : Fin k, ((a j).1 : ℤ)) - ((a i).1 : ℤ) := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      have := Finset.add_sum_erase Finset.univ (fun j : Fin k => ((a j).1 : ℤ)) (Finset.mem_univ i)
      linarith
    have hfun_cond :
        (fun j : Fin k => if j = i then (0 : ℤ) else -(Function.update (fun j => ((a j).1 : ℤ)) i (v.1 : ℤ) j)) =
        (fun j : Fin k => ((if j = i then ((a i).1 : ℤ) else 0) + (-((a j).1 : ℤ)))) := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Function.update_of_ne hj]
    rw [hsum_upd, hfun_cond]
    have hcomm_Ti : ∀ y, shiftEquiv T (fun j => if j = i then ((a i).1 : ℤ) else 0) y =
        autoPow (T i) ((a i).1 : ℤ) y := by
      intro y
      have hgen : ∀ {m : ℕ} (U : Fin m → X ≃ᵐ X) (idx : Fin m) (d : ℤ) (z : X),
          shiftEquiv U (fun j => if j = idx then d else 0) z = autoPow (U idx) d z := by
        intro m
        induction m with
        | zero => intro U idx; exact Fin.elim0 idx
        | succ m ih =>
          intro U idx d z
          simp only [shiftEquiv, MeasurableEquiv.trans_apply]
          refine Fin.cases ?_ ?_ idx
          · have htail0 : (fun j : Fin m => if j.succ = (0 : Fin (m + 1)) then d else 0) = fun _ => 0 := by
              funext j; simp [Fin.succ_ne_zero]
            simp only [ite_true, htail0, shiftEquiv_zero]
          · intro idx'
            have h0ne : ¬((0 : Fin (m + 1)) = idx'.succ) := (Fin.succ_ne_zero idx').symm
            have htail : (fun j : Fin m => if j.succ = idx'.succ then d else 0) =
                fun j : Fin m => if j = idx' then d else 0 := by
              funext j; simp [Fin.succ_inj]
            simp only [h0ne, ite_false, autoPow_zero, htail]
            exact ih (fun j => U j.succ) idx' d z
      exact hgen T i ((a i).1 : ℤ) y
    rw [shiftEquiv_add T hT.commute, hcomm_Ti, ← autoPow_add]
    have hpush : shiftEquiv T (fun j => -((a j).1 : ℤ)) (autoPow (T i) (c : ℤ) x) =
        autoPow (T i) (c : ℤ) (S_a a x) := by
      exact (autoPow_shiftEquiv_comm (T i) T (fun j => hT.commute i j) (c : ℤ) _ x).symm
    rw [hpush, ← autoPow_add]
    refine congrArg (fun z => autoPow (T i) z (S_a a x)) ?_
    push_cast; ring
  -- Express `∫ ‖B x‖^2 dμ` as `Re ∫ r^{-(k+1)} ∑_a ∑_v Dx x a * ∏_i Fx x i a v dμ`
  let I : ℝ := ∫ x, ‖B x‖ ^ 2 ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hI_eq : I = RCLike.re (∫ x, ((r : ℂ) ^ (k + 1))⁻¹ *
      ∑ a : Fin k → Fin r, ∑ v : Fin r, Dx x a * ∏ i : Fin k, Fx x i a v ∂μ) := by
    have hint_term : ∀ a : Fin k → Fin r, Integrable (fun x =>
        ∑ v : Fin r, Dx x a * ∏ i : Fin k, Fx x i a v) μ := by
      intro a
      refine integrable_finset_sum' _ fun v _ => Integrable.of_bound ?_ 1 ?_
      · refine ((continuous_star.measurable.comp (hB_meas.comp (S_a a).measurable)).mul
          (Finset.measurable_prod _ fun i _ => (hf_meas i).comp
            ((shiftEquiv (boxDirs T i) _).measurable.comp (autoPow (T i) _).measurable))).aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, norm_star, norm_prod]
        calc ‖B (S_a a x)‖ * ∏ i : Fin k, ‖Fx x i a v‖
            ≤ 1 * 1 := mul_le_mul (hB_bdd _)
              (prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) (fun i _ => hf_bdd i _))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hint_orig : ∀ a : Fin k → Fin r, Integrable (fun x =>
        ∑ v : Fin r, star (B x) *
          ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x)) μ := by
      intro a
      refine integrable_finset_sum' _ fun v _ => Integrable.of_bound ?_ 1 ?_
      · refine ((continuous_star.measurable.comp hB_meas).mul
          (Finset.measurable_prod _ fun i _ => (hf_meas i).comp (autoPow (T i) _).measurable)).aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, norm_star, norm_prod]
        calc ‖B x‖ * _ ≤ 1 * 1 := mul_le_mul (hB_bdd x)
              (prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) (fun i _ => hf_bdd i _))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hint_B2 : Integrable (fun x => ((‖B x‖ ^ 2 : ℝ) : ℂ)) μ := by
      refine Integrable.of_bound (Complex.continuous_ofReal.measurable.comp (hB_meas.norm.pow_const 2)).aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (B x), hB_bdd x]
    have hre_I : I = RCLike.re (∫ x, ((‖B x‖ ^ 2 : ℝ) : ℂ) ∂μ) := by
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_B2
      have hpt : ∀ x, Complex.reCLM ((‖B x‖ ^ 2 : ℝ) : ℂ) = ‖B x‖ ^ 2 := fun x => Complex.ofReal_re _
      simp_rw [hpt] at hcomm
      exact hcomm
    rw [hre_I]
    congr 1
    have hpoint : (fun x => ((‖B x‖ ^ 2 : ℝ) : ℂ)) = fun x =>
        ((r : ℂ) ^ (k + 1))⁻¹ * ∑ a : Fin k → Fin r, ∑ v : Fin r,
          star (B x) * ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x) := by
      funext x
      have hsq : ((‖B x‖ ^ 2 : ℝ) : ℂ) = star (B x) * B x := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, mul_comm]
      rw [hsq]
      conv_lhs =>
        arg 2
        rw [show B x = ((r : ℂ) ^ (k + 1))⁻¹ *
          ∑ a : Fin k → Fin r, ∑ v : Fin r,
            ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x) by
          dsimp only [B, convolvedAvg]; simp [hr0]]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [hpoint, integral_const_mul, integral_const_mul,
      integral_finset_sum' _ (fun a _ => hint_orig a),
      integral_finset_sum' _ (fun a _ => hint_term a)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmp := (hS_mp a).integral_comp' (g := fun x =>
      ∑ v : Fin r, star (B x) *
        ∏ i : Fin k, f i (autoPow (T i) ((c + v.1 + ∑ j : Fin k, (a j).1 : ℕ) : ℤ) x))
    rw [← hmp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [horbit]
  -- Apply pointwise `two_faces_inequality`
  let F0x (x : X) : ℝ := finiteCubeBoxPow (fun b : Fin k → Fin r =>
    f ⟨0, by omega⟩ (shiftEquiv (boxDirs T ⟨0, by omega⟩) (fun j => ((b j).1 : ℤ))
      (autoPow (T ⟨0, by omega⟩) (c : ℤ) x)))
  let F1x (x : X) : ℝ := finiteCubeBoxPow (fun b : Fin k → Fin r =>
    f ⟨1, by omega⟩ (shiftEquiv (boxDirs T ⟨1, by omega⟩) (fun j => ((b j).1 : ℤ))
      (autoPow (T ⟨1, by omega⟩) (c : ℤ) x)))
  let Ax (x : X) : ℝ := Real.sqrt (((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖Dx x a‖ ^ 2)
  let Ux (x : X) : ℝ := (F0x x) ^ ((1 : ℝ) / ((2 : ℝ) ^ k))
  let Vx (x : X) : ℝ := (F1x x) ^ ((1 : ℝ) / ((2 : ℝ) ^ k))
  have hF0_nn : ∀ x, 0 ≤ F0x x := fun x => finiteCubeBoxPow_nonneg (by omega) _
  have hF1_nn : ∀ x, 0 ≤ F1x x := fun x => finiteCubeBoxPow_nonneg (by omega) _
  have hF0_bdd : ∀ x, F0x x ≤ 1 := by
    intro x
    dsimp only [F0x, finiteCubeBoxPow]; rw [if_neg hr0]
    calc ((r : ℝ) ^ (2 * k))⁻¹ * _
        ≤ ((r : ℝ) ^ (2 * k))⁻¹ * ∑ _a0 : Fin k → Fin r, ∑ _a1 : Fin k → Fin r, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a0 _ =>
            Finset.sum_le_sum fun a1 _ => ?_) (by positivity)
          calc RCLike.re _ ≤ ‖∏ ω : Fin k → Bool, _‖ := Complex.re_le_norm _
            _ = ∏ ω : Fin k → Bool, ‖_‖ := norm_prod _ _
            _ ≤ 1 := prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun ω _ => by
                split_ifs
                · exact hf_bdd _ _
                · rw [norm_star]; exact hf_bdd _ _
      _ = 1 := by
          simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, two_mul, pow_add]
          field_simp
  have hF1_bdd : ∀ x, F1x x ≤ 1 := by
    intro x
    dsimp only [F1x, finiteCubeBoxPow]; rw [if_neg hr0]
    calc ((r : ℝ) ^ (2 * k))⁻¹ * _
        ≤ ((r : ℝ) ^ (2 * k))⁻¹ * ∑ _a0 : Fin k → Fin r, ∑ _a1 : Fin k → Fin r, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a0 _ =>
            Finset.sum_le_sum fun a1 _ => ?_) (by positivity)
          calc RCLike.re _ ≤ ‖∏ ω : Fin k → Bool, _‖ := Complex.re_le_norm _
            _ = ∏ ω : Fin k → Bool, ‖_‖ := norm_prod _ _
            _ ≤ 1 := prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun ω _ => by
                split_ifs
                · exact hf_bdd _ _
                · rw [norm_star]; exact hf_bdd _ _
      _ = 1 := by
          simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, two_mul, pow_add]
          field_simp
  have hF0_meas : Measurable F0x := by
    have hF0eq : F0x = fun x => ((r : ℝ) ^ (2 * k))⁻¹ *
        ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
          RCLike.re (∏ ω : Fin k → Bool,
            let pt : Fin k → Fin r := fun j => if ω j then a1 j else a0 j
            if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
              f ⟨0, by omega⟩ (shiftEquiv (boxDirs T ⟨0, by omega⟩) (fun j => ((pt j).1 : ℤ))
                (autoPow (T ⟨0, by omega⟩) (c : ℤ) x))
            else star (f ⟨0, by omega⟩ (shiftEquiv (boxDirs T ⟨0, by omega⟩) (fun j => ((pt j).1 : ℤ))
                (autoPow (T ⟨0, by omega⟩) (c : ℤ) x)))) := by
      funext x; dsimp only [F0x, finiteCubeBoxPow]; simp [hr0]
    rw [hF0eq]
    refine measurable_const.mul (Finset.measurable_sum _ fun a0 _ =>
      Finset.measurable_sum _ fun a1 _ => Complex.reCLM.continuous.measurable.comp
        (Finset.measurable_prod _ fun ω _ => by
          split_ifs
          · exact (hf_meas _).comp ((shiftEquiv _ _).measurable.comp (autoPow _ _).measurable)
          · exact continuous_star.measurable.comp ((hf_meas _).comp
              ((shiftEquiv _ _).measurable.comp (autoPow _ _).measurable))))
  have hF1_meas : Measurable F1x := by
    have hF1eq : F1x = fun x => ((r : ℝ) ^ (2 * k))⁻¹ *
        ∑ a0 : Fin k → Fin r, ∑ a1 : Fin k → Fin r,
          RCLike.re (∏ ω : Fin k → Bool,
            let pt : Fin k → Fin r := fun j => if ω j then a1 j else a0 j
            if ((Finset.univ.filter (fun j => ω j)).card % 2 = 0) then
              f ⟨1, by omega⟩ (shiftEquiv (boxDirs T ⟨1, by omega⟩) (fun j => ((pt j).1 : ℤ))
                (autoPow (T ⟨1, by omega⟩) (c : ℤ) x))
            else star (f ⟨1, by omega⟩ (shiftEquiv (boxDirs T ⟨1, by omega⟩) (fun j => ((pt j).1 : ℤ))
                (autoPow (T ⟨1, by omega⟩) (c : ℤ) x)))) := by
      funext x; dsimp only [F1x, finiteCubeBoxPow]; simp [hr0]
    rw [hF1eq]
    refine measurable_const.mul (Finset.measurable_sum _ fun a0 _ =>
      Finset.measurable_sum _ fun a1 _ => Complex.reCLM.continuous.measurable.comp
        (Finset.measurable_prod _ fun ω _ => by
          split_ifs
          · exact (hf_meas _).comp ((shiftEquiv _ _).measurable.comp (autoPow _ _).measurable)
          · exact continuous_star.measurable.comp ((hf_meas _).comp
              ((shiftEquiv _ _).measurable.comp (autoPow _ _).measurable))))
  have hA_meas : Measurable Ax := by
    refine Real.continuous_sqrt.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun a _ =>
        ((continuous_star.measurable.comp (hB_meas.comp (S_a a).measurable)).norm.pow_const 2)))
  have hA_bdd : ∀ x, 0 ≤ Ax x ∧ Ax x ≤ 1 := by
    intro x
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_le_one]
    calc ((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖Dx x a‖ ^ 2
        ≤ ((r : ℝ) ^ k)⁻¹ * ∑ _a : Fin k → Fin r, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
          dsimp only [Dx]; rw [norm_star]; nlinarith [norm_nonneg (B (S_a a x)), hB_bdd (S_a a x)]
      _ = 1 := by
          simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]
          field_simp
  have hU_bdd : ∀ x, 0 ≤ Ux x ∧ Ux x ≤ 1 := fun x =>
    ⟨Real.rpow_nonneg (hF0_nn x) _, Real.rpow_le_one (hF0_nn x) (hF0_bdd x) (by positivity)⟩
  have hV_bdd : ∀ x, 0 ≤ Vx x ∧ Vx x ≤ 1 := fun x =>
    ⟨Real.rpow_nonneg (hF1_nn x) _, Real.rpow_le_one (hF1_nn x) (hF1_bdd x) (by positivity)⟩
  have hpt_twofaces : ∀ x,
      ‖((r : ℂ) ^ (k + 1))⁻¹ *
        ∑ a : Fin k → Fin r, ∑ v : Fin r, Dx x a * ∏ i : Fin k, Fx x i a v‖ ≤
      Ax x * (Ux x * Vx x) := by
    intro x
    have htf := two_faces_inequality hk hr (Dx x) (Fx x)
      (fun i a a' v ha => by
        dsimp only [Fx]; congr 3; funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, ha j hj])
      (fun i _ a v => hf_bdd i _)
    have h0eq : (fun b : Fin k → Fin r =>
        Fx x ⟨0, by omega⟩ (fun j => if j.1 = 0 then ⟨0, hr⟩ else b j) (b ⟨0, by omega⟩)) =
      (fun b : Fin k → Fin r =>
        f ⟨0, by omega⟩ (shiftEquiv (boxDirs T ⟨0, by omega⟩) (fun j => ((b j).1 : ℤ))
          (autoPow (T ⟨0, by omega⟩) (c : ℤ) x))) := by
      funext b; dsimp only [Fx]; congr 3; funext j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp
      · have hj1 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [Function.update_of_ne hj, hj1]
    have h1eq : (fun b : Fin k → Fin r =>
        Fx x ⟨1, by omega⟩ (fun j => if j.1 = 1 then ⟨0, hr⟩ else b j) (b ⟨1, by omega⟩)) =
      (fun b : Fin k → Fin r =>
        f ⟨1, by omega⟩ (shiftEquiv (boxDirs T ⟨1, by omega⟩) (fun j => ((b j).1 : ℤ))
          (autoPow (T ⟨1, by omega⟩) (c : ℤ) x))) := by
      funext b; dsimp only [Fx]; congr 3; funext j
      by_cases hj : j = ⟨1, by omega⟩
      · subst hj; simp
      · have hj1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
        simp [Function.update_of_ne hj, hj1]
    have hbound := htf.2.2
    rw [h0eq, h1eq] at hbound
    simpa [Ax, Ux, Vx, F0x, F1x, mul_assoc] using hbound
  -- Integrate pointwise bound: I ≤ ∫ Ax * (Ux * Vx)
  have hint_lhs : Integrable (fun x => ‖((r : ℂ) ^ (k + 1))⁻¹ *
      ∑ a : Fin k → Fin r, ∑ v : Fin r, Dx x a * ∏ i : Fin k, Fx x i a v‖) μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · refine ((measurable_const.mul (Finset.measurable_sum _ fun a _ =>
        Finset.measurable_sum _ fun v _ =>
          (continuous_star.measurable.comp (hB_meas.comp (S_a a).measurable)).mul
            (Finset.measurable_prod _ fun i _ => (hf_meas i).comp
              ((shiftEquiv _ _).measurable.comp (autoPow _ _).measurable)))).norm).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hpt_twofaces x).trans (by
        have ha := hA_bdd x; have hu := hU_bdd x; have hv := hV_bdd x
        nlinarith [mul_le_one₀ hu.2 hv.1 hv.2])
  have hint_rhs : Integrable (fun x => Ax x * (Ux x * Vx x)) μ := by
    refine Integrable.of_bound ((hA_meas.mul ((hF0_meas.pow_const _).mul (hF1_meas.pow_const _)))).aestronglyMeasurable 1 ?_
    filter_upwards with x
    have ha := hA_bdd x; have hu := hU_bdd x; have hv := hV_bdd x
    rw [Real.norm_of_nonneg (mul_nonneg ha.1 (mul_nonneg hu.1 hv.1))]
    nlinarith [mul_le_one₀ hu.2 hv.1 hv.2]
  have hI_le_int : I ≤ ∫ x, Ax x * (Ux x * Vx x) ∂μ := by
    calc I = RCLike.re (∫ x, ((r : ℂ) ^ (k + 1))⁻¹ *
              ∑ a : Fin k → Fin r, ∑ v : Fin r, Dx x a * ∏ i : Fin k, Fx x i a v ∂μ) := hI_eq
      _ ≤ ‖∫ x, ((r : ℂ) ^ (k + 1))⁻¹ *
              ∑ a : Fin k → Fin r, ∑ v : Fin r, Dx x a * ∏ i : Fin k, Fx x i a v ∂μ‖ :=
          Complex.re_le_norm _
      _ ≤ ∫ x, ‖((r : ℂ) ^ (k + 1))⁻¹ *
              ∑ a : Fin k → Fin r, ∑ v : Fin r, Dx x a * ∏ i : Fin k, Fx x i a v‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, Ax x * (Ux x * Vx x) ∂μ :=
          integral_mono hint_lhs hint_rhs hpt_twofaces
  -- Two Cauchy-Schwarz steps: ∫ A (U V) ≤ √(∫ A^2) * (∫ U^4)^{1/4} * (∫ V^4)^{1/4}
  have hint_A2 : Integrable (fun x => (Ax x) ^ 2) μ := by
    refine Integrable.of_bound (hA_meas.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with x; have ha := hA_bdd x
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
  have hint_U2V2 : Integrable (fun x => (Ux x * Vx x) ^ 2) μ := by
    refine Integrable.of_bound (((hF0_meas.pow_const _).mul (hF1_meas.pow_const _)).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with x; have hu := hU_bdd x; have hv := hV_bdd x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have huv := mul_le_one₀ hu.2 hv.1 hv.2
    nlinarith [mul_nonneg hu.1 hv.1]
  have hint_U4 : Integrable (fun x => ((Ux x) ^ 2) ^ 2) μ := by
    refine Integrable.of_bound (((hF0_meas.pow_const _).pow_const 2).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with x; have hu := hU_bdd x
    have hu2 : (Ux x) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (Ux x)]
  have hint_V4 : Integrable (fun x => ((Vx x) ^ 2) ^ 2) μ := by
    refine Integrable.of_bound (((hF1_meas.pow_const _).pow_const 2).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with x; have hv := hV_bdd x
    have hv2 : (Vx x) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (Vx x)]
  have hcs1 := integral_mul_le_sqrt_mul_sqrt Ax (fun x => Ux x * Vx x) hint_A2 hint_U2V2 hint_rhs
  have hcs2 := integral_mul_le_sqrt_mul_sqrt (fun x => (Ux x) ^ 2) (fun x => (Vx x) ^ 2)
    hint_U4 hint_V4 (by simpa [mul_pow] using hint_U2V2)
  -- Identify `∫ (Ax x)^2 dμ = I`
  have hA2_eq : ∫ x, (Ax x) ^ 2 ∂μ = I := by
    have hsq : ∀ x, (Ax x) ^ 2 = ((r : ℝ) ^ k)⁻¹ * ∑ a : Fin k → Fin r, ‖B (S_a a x)‖ ^ 2 := by
      intro x
      dsimp only [Ax, Dx]
      rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      congr 1; refine Finset.sum_congr rfl fun a _ => by rw [norm_star]
    simp_rw [hsq]
    rw [integral_const_mul, integral_finset_sum' _ (fun a _ => by
      refine Integrable.of_bound ((hB_meas.comp (S_a a).measurable).norm.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards with x; rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (B (S_a a x)), hB_bdd (S_a a x)])]
    have heach : ∀ a : Fin k → Fin r, ∫ x, ‖B (S_a a x)‖ ^ 2 ∂μ = I := fun a =>
      (hS_mp a).integral_comp' (g := fun x => ‖B x‖ ^ 2)
    simp_rw [heach]
    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]
    field_simp
  -- Bound `∫ U^4` and `∫ V^4` by `gammaBox`
  have hU4_eq : ∀ x, ((Ux x) ^ 2) ^ 2 = (F0x x) ^ ((1 : ℝ) / ((2 : ℝ) ^ (k - 2))) := by
    intro x
    dsimp only [Ux]
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (hF0_nn x)]
    congr 1; push_cast
    have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, show k - 2 + 2 = k by omega]
    rw [h2]; field_simp
  have hV4_eq : ∀ x, ((Vx x) ^ 2) ^ 2 = (F1x x) ^ ((1 : ℝ) / ((2 : ℝ) ^ (k - 2))) := by
    intro x
    dsimp only [Vx]
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (hF1_nn x)]
    congr 1; push_cast
    have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, show k - 2 + 2 = k by omega]
    rw [h2]; field_simp
  have hF0_int : ∫ x, F0x x ∂μ = gammaBoxPow μ (boxDirs T ⟨0, by omega⟩) r (f ⟨0, by omega⟩) := by
    have h1 := (measurePreserving_autoPow (hT.measurePreserving ⟨0, by omega⟩) (c : ℤ)).integral_comp'
      (g := fun y => finiteCubeBoxPow (fun b : Fin k → Fin r =>
        f ⟨0, by omega⟩ (shiftEquiv (boxDirs T ⟨0, by omega⟩) (fun j => ((b j).1 : ℤ)) y)))
    have h2 := gammaBoxPow_eq_integral_finiteCubeBoxPow (boxDirs T ⟨0, by omega⟩)
      (commuting_boxDirs T hT ⟨0, by omega⟩) r (f ⟨0, by omega⟩) (hf_meas _) (hf_bdd _)
    exact h1.trans h2.symm
  have hF1_int : ∫ x, F1x x ∂μ = gammaBoxPow μ (boxDirs T ⟨1, by omega⟩) r (f ⟨1, by omega⟩) := by
    have h1 := (measurePreserving_autoPow (hT.measurePreserving ⟨1, by omega⟩) (c : ℤ)).integral_comp'
      (g := fun y => finiteCubeBoxPow (fun b : Fin k → Fin r =>
        f ⟨1, by omega⟩ (shiftEquiv (boxDirs T ⟨1, by omega⟩) (fun j => ((b j).1 : ℤ)) y)))
    have h2 := gammaBoxPow_eq_integral_finiteCubeBoxPow (boxDirs T ⟨1, by omega⟩)
      (commuting_boxDirs T hT ⟨1, by omega⟩) r (f ⟨1, by omega⟩) (hf_meas _) (hf_bdd _)
    exact h1.trans h2.symm
  have hU4_le : ∫ x, ((Ux x) ^ 2) ^ 2 ∂μ ≤
      (gammaBoxPow μ (boxDirs T ⟨0, by omega⟩) r (f ⟨0, by omega⟩)) ^ ((1 : ℝ) / ((2 : ℝ) ^ (k - 2))) := by
    simp_rw [hU4_eq]
    rw [← hF0_int]
    exact integral_rpow_inv_two_pow_le (k - 2) F0x hF0_meas hF0_nn ⟨1, hF0_bdd⟩
  have hV4_le : ∫ x, ((Vx x) ^ 2) ^ 2 ∂μ ≤
      (gammaBoxPow μ (boxDirs T ⟨1, by omega⟩) r (f ⟨1, by omega⟩)) ^ ((1 : ℝ) / ((2 : ℝ) ^ (k - 2))) := by
    simp_rw [hV4_eq]
    rw [← hF1_int]
    exact integral_rpow_inv_two_pow_le (k - 2) F1x hF1_meas hF1_nn ⟨1, hF1_bdd⟩
  -- Combine into `I ≤ √I * Γ_{1,r} * Γ_{2,r}`
  set G0 := gammaBoxPow μ (boxDirs T ⟨0, by omega⟩) r (f ⟨0, by omega⟩)
  set G1 := gammaBoxPow μ (boxDirs T ⟨1, by omega⟩) r (f ⟨1, by omega⟩)
  have hG0_nn : 0 ≤ G0 := gammaBoxPow_nonneg (by omega) _ (commuting_boxDirs T hT _) r _ (hf_meas _) (hf_bdd _)
  have hG1_nn : 0 ≤ G1 := gammaBoxPow_nonneg (by omega) _ (commuting_boxDirs T hT _) r _ (hf_meas _) (hf_bdd _)
  have hsqrt4_eq : ∀ y : ℝ, 0 ≤ y →
      Real.sqrt (Real.sqrt (y ^ ((1 : ℝ) / ((2 : ℝ) ^ (k - 2))))) =
      y ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) := by
    intro y hy
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy, ← Real.rpow_mul hy]
    congr 1
    have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, show k - 2 + 2 = k by omega]
    rw [h2]; ring
  have hI_bound : I ≤ Real.sqrt I * (G0 ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) * G1 ^ ((1 : ℝ) / ((2 : ℝ) ^ k))) := by
    have h1 : Real.sqrt (∫ x, (Ux x * Vx x) ^ 2 ∂μ) ≤
        G0 ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) * G1 ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) := by
      calc Real.sqrt (∫ x, (Ux x * Vx x) ^ 2 ∂μ)
          = Real.sqrt (∫ x, (Ux x) ^ 2 * (Vx x) ^ 2 ∂μ) := by simp_rw [mul_pow]
        _ ≤ Real.sqrt (Real.sqrt (∫ x, ((Ux x) ^ 2) ^ 2 ∂μ) *
              Real.sqrt (∫ x, ((Vx x) ^ 2) ^ 2 ∂μ)) := Real.sqrt_le_sqrt hcs2
        _ = Real.sqrt (Real.sqrt (∫ x, ((Ux x) ^ 2) ^ 2 ∂μ)) *
              Real.sqrt (Real.sqrt (∫ x, ((Vx x) ^ 2) ^ 2 ∂μ)) :=
            Real.sqrt_mul (Real.sqrt_nonneg _) _
        _ ≤ Real.sqrt (Real.sqrt (G0 ^ ((1 : ℝ) / ((2 : ℝ) ^ (k - 2))))) *
              Real.sqrt (Real.sqrt (G1 ^ ((1 : ℝ) / ((2 : ℝ) ^ (k - 2))))) := by
            gcongr
        _ = G0 ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) * G1 ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) := by
            rw [hsqrt4_eq G0 hG0_nn, hsqrt4_eq G1 hG1_nn]
    calc I ≤ ∫ x, Ax x * (Ux x * Vx x) ∂μ := hI_le_int
      _ ≤ Real.sqrt (∫ x, (Ax x) ^ 2 ∂μ) * Real.sqrt (∫ x, (Ux x * Vx x) ^ 2 ∂μ) := hcs1
      _ = Real.sqrt I * Real.sqrt (∫ x, (Ux x * Vx x) ^ 2 ∂μ) := by rw [hA2_eq]
      _ ≤ Real.sqrt I * (G0 ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) * G1 ^ ((1 : ℝ) / ((2 : ℝ) ^ k))) := by gcongr
  -- Conclude `I ≤ G0^(2/2^k) * G1^(2/2^k) = twoBoxProd`
  set R : ℝ := G0 ^ ((1 : ℝ) / ((2 : ℝ) ^ k)) * G1 ^ ((1 : ℝ) / ((2 : ℝ) ^ k))
  have hR_nn : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hG0_nn _) (Real.rpow_nonneg hG1_nn _)
  have hI_le_R2 : I ≤ R ^ 2 := by
    by_cases hI0 : I = 0
    · rw [hI0]; exact sq_nonneg R
    · have hsq_pos : 0 < Real.sqrt I := Real.sqrt_pos.mpr (lt_of_le_of_ne hI_nn (Ne.symm hI0))
      have hsq_le : Real.sqrt I ≤ R := by
        have h1 : Real.sqrt I * Real.sqrt I ≤ Real.sqrt I * R := by
          rwa [Real.mul_self_sqrt hI_nn]
        exact le_of_mul_le_mul_left h1 hsq_pos
      calc I = (Real.sqrt I) ^ 2 := (Real.sq_sqrt hI_nn).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg I) hsq_le 2
  have hR2_eq : R ^ 2 = twoBoxProd hk μ T f r := by
    unfold twoBoxProd gammaBox
    rw [max_eq_right hG0_nn, max_eq_right hG1_nn]
    dsimp only [R, G0, G1]
    ring
  rwa [← hR2_eq]

/-! ### Polynomial decomposition and `L^2` bound for sharp dyadic intervals (`L4612-L4628`) -/

/-- Linear evaluation of a real polynomial `P` against a shifted orbit sequence `g : ℕ → X → ℂ`. -/
private def polyAvg {X : Type*} (g : ℕ → X → ℂ) (s : ℕ) (P : Polynomial ℝ) (x : X) : ℂ :=
  P.sum (fun d c => (c : ℂ) * g (s + d) x)

private lemma polyAvg_zero {X : Type*} (g : ℕ → X → ℂ) (s : ℕ) (x : X) :
    polyAvg g s 0 x = 0 := by
  simp [polyAvg]

private lemma polyAvg_add {X : Type*} (g : ℕ → X → ℂ) (s : ℕ) (P Q : Polynomial ℝ) (x : X) :
    polyAvg g s (P + Q) x = polyAvg g s P x + polyAvg g s Q x := by
  unfold polyAvg
  rw [Polynomial.sum_add_index]
  · intro _; simp
  · intro _ _ _; push_cast; ring

private lemma polyAvg_smul {X : Type*} (g : ℕ → X → ℂ) (s : ℕ) (c : ℝ) (P : Polynomial ℝ) (x : X) :
    polyAvg g s (c • P) x = (c : ℂ) * polyAvg g s P x := by
  unfold polyAvg
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  have hsub : (c • P).support ⊆ P.support := Polynomial.support_smul c P
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  · intro d _ hd
    have hc : (c • P).coeff d = 0 := Polynomial.notMem_support_iff.mp hd
    rw [Polynomial.coeff_smul, smul_eq_mul] at hc
    rw [← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_zero, zero_mul]

private lemma polyAvg_finset_sum {X ι : Type*} (g : ℕ → X → ℂ) (s : ℕ) (t : Finset ι)
    (P : ι → Polynomial ℝ) (x : X) :
    polyAvg g s (∑ i ∈ t, P i) x = ∑ i ∈ t, polyAvg g s (P i) x := by
  classical
  induction t using Finset.induction with
  | empty => simp [polyAvg_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyAvg_add, ih]

private lemma polyAvg_monomial {X : Type*} (g : ℕ → X → ℂ) (s d : ℕ) (c : ℝ) (x : X) :
    polyAvg g s (Polynomial.monomial d c) x = (c : ℂ) * g (s + d) x := by
  unfold polyAvg
  rw [Polynomial.sum_monomial_index]
  simp

private lemma polyAvg_X_pow {X : Type*} (g : ℕ → X → ℂ) (s d : ℕ) (x : X) :
    polyAvg g s ((Polynomial.X : Polynomial ℝ) ^ d) x = g (s + d) x := by
  rw [Polynomial.X_pow_eq_monomial, polyAvg_monomial]
  simp

private lemma polyAvg_X_pow_mul {X : Type*} (g : ℕ → X → ℂ) (s d : ℕ) (Q : Polynomial ℝ) (x : X) :
    polyAvg g s ((Polynomial.X : Polynomial ℝ) ^ d * Q) x = polyAvg g (s + d) Q x := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum, polyAvg_finset_sum]
  unfold polyAvg
  rw [Polynomial.sum_def]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (Polynomial.X : Polynomial ℝ) ^ d * (Polynomial.C (Q.coeff e) * Polynomial.X ^ e) =
      Polynomial.monomial (d + e) (Q.coeff e) := by
    rw [← Polynomial.smul_eq_C_mul, mul_smul_comm, ← pow_add, Polynomial.X_pow_eq_monomial,
      Polynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1]
  exact (polyAvg_monomial g s (d + e) (Q.coeff e) x).trans (by rw [Nat.add_assoc])

private lemma polyAvg_mul {X : Type*} (g : ℕ → X → ℂ) (s : ℕ) (P Q : Polynomial ℝ) (x : X) :
    polyAvg g s (P * Q) x = ∑ d ∈ P.support, (P.coeff d : ℂ) * polyAvg g (s + d) Q x := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [Finset.sum_mul, polyAvg_finset_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc, polyAvg_smul, polyAvg_X_pow_mul]

/-- Coefficient `ℓ¹` norm of a real polynomial. -/
private def polyL1 (P : Polynomial ℝ) : ℝ :=
  ∑ d ∈ P.support, |P.coeff d|

private lemma polyL1_nonneg (P : Polynomial ℝ) : 0 ≤ polyL1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma polyL1_zero : polyL1 0 = 0 := by simp [polyL1]

private lemma polyL1_one : polyL1 1 = 1 := by
  unfold polyL1
  have h1 : (1 : Polynomial ℝ) = Polynomial.monomial 0 (1 : ℝ) := by simp
  rw [h1, Polynomial.support_monomial 0 one_ne_zero]
  simp

private lemma polyL1_X_pow (n : ℕ) : polyL1 ((Polynomial.X : Polynomial ℝ) ^ n) = 1 := by
  unfold polyL1
  rw [Polynomial.X_pow_eq_monomial, Polynomial.support_monomial n one_ne_zero]
  simp

private lemma polyL1_smul (c : ℝ) (P : Polynomial ℝ) : polyL1 (c • P) = |c| * polyL1 P := by
  unfold polyL1
  rw [Finset.mul_sum]
  have hsub : (c • P).support ⊆ P.support := Polynomial.support_smul c P
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_smul, smul_eq_mul, abs_mul]
  · intro d _ hd
    have hc : (c • P).coeff d = 0 := Polynomial.notMem_support_iff.mp hd
    rw [Polynomial.coeff_smul, smul_eq_mul] at hc
    rw [← abs_mul, hc, abs_zero]

private lemma polyL1_add_le (P Q : Polynomial ℝ) : polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  unfold polyL1
  let U := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ U := Polynomial.support_add
  have h1 : ∑ d ∈ (P + Q).support, |(P + Q).coeff d| = ∑ d ∈ U, |(P + Q).coeff d| := by
    refine Finset.sum_subset hPQ fun d _ hd => ?_
    have hc : (P + Q).coeff d = 0 := Polynomial.notMem_support_iff.mp hd
    rw [hc, abs_zero]
  have h2 : ∑ d ∈ P.support, |P.coeff d| = ∑ d ∈ U, |P.coeff d| := by
    refine Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_
    have hc : P.coeff d = 0 := Polynomial.notMem_support_iff.mp hd
    rw [hc, abs_zero]
  have h3 : ∑ d ∈ Q.support, |Q.coeff d| = ∑ d ∈ U, |Q.coeff d| := by
    refine Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_
    have hc : Q.coeff d = 0 := Polynomial.notMem_support_iff.mp hd
    rw [hc, abs_zero]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Polynomial.coeff_add]; exact abs_add_le _ _

private lemma polyL1_sub_le (P Q : Polynomial ℝ) : polyL1 (P - Q) ≤ polyL1 P + polyL1 Q := by
  rw [sub_eq_add_neg]
  calc polyL1 (P + -Q) ≤ polyL1 P + polyL1 (-Q) := polyL1_add_le P (-Q)
    _ = polyL1 P + polyL1 Q := by
        congr 1
        have : -Q = (-1 : ℝ) • Q := by simp
        rw [this, polyL1_smul]; simp

private lemma polyL1_finset_sum_le {ι : Type*} (s : Finset ι) (P : ι → Polynomial ℝ) :
    polyL1 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, polyL1 (P i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyL1_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1_add_le _ _).trans (by gcongr)

private lemma polyL1_mul_le (P Q : Polynomial ℝ) : polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  unfold polyL1
  calc ∑ n ∈ (P * Q).support, |(P * Q).coeff n|
      ≤ ∑ n ∈ (P * Q).support, ∑ p ∈ Finset.antidiagonal n, |P.coeff p.1| * |Q.coeff p.2| := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Polynomial.coeff_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => by rw [abs_mul])
    _ = ∑ n ∈ (P * Q).support, ∑ p ∈ (P.support ×ˢ Q.support).filter (fun p => p.1 + p.2 = n),
          |P.coeff p.1| * |Q.coeff p.2| := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hsub : (P.support ×ˢ Q.support).filter (fun p => p.1 + p.2 = n) ⊆ Finset.antidiagonal n := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢; exact hp.2
        symm
        refine Finset.sum_subset hsub fun p hp hnot => ?_
        simp only [Finset.mem_antidiagonal] at hp
        simp only [Finset.mem_filter, Finset.mem_product, hp, and_true, not_and] at hnot
        by_cases h1 : p.1 ∈ P.support
        · have h2 : p.2 ∉ Q.support := hnot h1
          simp [Polynomial.notMem_support_iff.mp h2]
        · simp [Polynomial.notMem_support_iff.mp h1]
    _ ≤ ∑ p ∈ P.support ×ˢ Q.support, |P.coeff p.1| * |Q.coeff p.2| := by
        have hsub : (P * Q).support ⊆ (P.support ×ˢ Q.support).image (fun p => p.1 + p.2) := by
          intro n hn
          have hne : (P * Q).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
          rw [Polynomial.coeff_mul] at hne
          obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [Finset.mem_antidiagonal] at hp
          refine Finset.mem_image.mpr ⟨p, ?_, hp⟩
          simp only [Finset.mem_product, Polynomial.mem_support_iff]
          exact ⟨left_ne_zero_of_mul hpne, right_ne_zero_of_mul hpne⟩
        calc ∑ n ∈ (P * Q).support, ∑ p ∈ (P.support ×ˢ Q.support).filter (fun p => p.1 + p.2 = n),
              |P.coeff p.1| * |Q.coeff p.2|
            ≤ ∑ n ∈ (P.support ×ˢ Q.support).image (fun p => p.1 + p.2),
                ∑ p ∈ (P.support ×ˢ Q.support).filter (fun p => p.1 + p.2 = n),
                  |P.coeff p.1| * |Q.coeff p.2| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
          _ = ∑ p ∈ P.support ×ˢ Q.support, |P.coeff p.1| * |Q.coeff p.2| :=
              Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
                (t := (P.support ×ˢ Q.support).image (fun p => p.1 + p.2))
                (fun p hp => Finset.mem_image_of_mem _ hp) _
    _ = (∑ d ∈ P.support, |P.coeff d|) * (∑ e ∈ Q.support, |Q.coeff e|) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        exact (Finset.mul_sum Q.support (fun e => |Q.coeff e|) |P.coeff d|).symm

private lemma polyL1_pow_le (P : Polynomial ℝ) : ∀ d : ℕ, polyL1 (P ^ d) ≤ (polyL1 P) ^ d
  | 0 => by simp [polyL1_one]
  | d + 1 => by
    rw [pow_succ, pow_succ]
    exact (polyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right (polyL1_pow_le P d) (polyL1_nonneg P))

/-- Uniform averaging polynomial `b_r(X) = r⁻¹ ∑_{t=0}^{r-1} X^t`. -/
private def bPoly (r : ℕ) : Polynomial ℝ :=
  ((r : ℝ)⁻¹) • ∑ t ∈ Finset.range r, (Polynomial.X : Polynomial ℝ) ^ t

private def halfOnePlus (r : ℕ) : Polynomial ℝ :=
  (1 / 2 : ℝ) • ((1 : Polynomial ℝ) + (Polynomial.X : Polynomial ℝ) ^ r)

private def auxPoly (k r : ℕ) : Polynomial ℝ :=
  (1 / 2 : ℝ) • ∑ d ∈ Finset.range k, (halfOnePlus r) ^ d

private lemma bPoly_one : bPoly 1 = 1 := by
  simp [bPoly]

private lemma bPoly_two_mul (r : ℕ) : bPoly (2 * r) = halfOnePlus r * bPoly r := by
  unfold bPoly halfOnePlus
  rw [smul_mul_smul_comm]
  have h1 : (2 * r : ℝ)⁻¹ = (1 / 2 : ℝ) * (r : ℝ)⁻¹ := by push_cast; ring
  have h2 : ((1 : Polynomial ℝ) + Polynomial.X ^ r) * ∑ t ∈ Finset.range r, Polynomial.X ^ t =
      ∑ t ∈ Finset.range (2 * r), Polynomial.X ^ t := by
    rw [add_mul, one_mul, Finset.mul_sum, show 2 * r = r + r by ring, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun t _ => (pow_add _ _ _).symm
  rw [Nat.cast_mul, Nat.cast_ofNat, ← h2]
  congr 1

private lemma one_sub_X_pow_mul_bPoly {j m : ℕ} (hjm : j ≤ m) :
    ((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ j)) * bPoly (2 ^ m) =
      (((2 : ℝ) ^ j) / ((2 : ℝ) ^ m)) • (bPoly (2 ^ j) * ((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m))) := by
  set r := 2 ^ j
  set L := 2 ^ m
  set q := 2 ^ (m - j)
  have hL : L = q * r := by
    dsimp only [L, q, r]; rw [← pow_add, show m - j + j = m by omega]
  have hblock : ∑ t ∈ Finset.range L, (Polynomial.X : Polynomial ℝ) ^ t =
      (∑ u ∈ Finset.range q, (Polynomial.X : Polynomial ℝ) ^ (u * r)) *
        ∑ t ∈ Finset.range r, (Polynomial.X : Polynomial ℝ) ^ t := by
    rw [hL, Finset.sum_mul]
    have hgen : ∀ n : ℕ, ∑ t ∈ Finset.range (n * r), (Polynomial.X : Polynomial ℝ) ^ t =
        ∑ u ∈ Finset.range n, (Polynomial.X : Polynomial ℝ) ^ (u * r) *
          ∑ t ∈ Finset.range r, (Polynomial.X : Polynomial ℝ) ^ t := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ => pow_add _ _ _
    exact hgen q
  have htele : ((1 : Polynomial ℝ) - Polynomial.X ^ r) *
      ∑ u ∈ Finset.range q, (Polynomial.X : Polynomial ℝ) ^ (u * r) =
      (1 : Polynomial ℝ) - Polynomial.X ^ L := by
    rw [hL]
    have hgen : ∀ n : ℕ, ((1 : Polynomial ℝ) - Polynomial.X ^ r) *
        ∑ u ∈ Finset.range n, (Polynomial.X : Polynomial ℝ) ^ (u * r) =
        (1 : Polynomial ℝ) - Polynomial.X ^ (n * r) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_add, Nat.succ_mul, add_comm r]
        ring
    exact hgen q
  unfold bPoly
  rw [mul_smul_comm, hblock, ← mul_assoc, htele, smul_mul_assoc, smul_smul]
  have hcoef : ((L : ℝ)⁻¹) = (((2 : ℝ) ^ j) / ((2 : ℝ) ^ m)) * ((r : ℝ)⁻¹) := by
    dsimp only [r, L]; push_cast
    have hrne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    field_simp
  rw [hcoef]
  congr 1; ring

private lemma one_sub_X_pow_mul_auxPoly (k r : ℕ) :
    ((1 : Polynomial ℝ) - Polynomial.X ^ r) * auxPoly k r =
      (1 : Polynomial ℝ) - (halfOnePlus r) ^ k := by
  unfold auxPoly
  have h1 : ((1 : Polynomial ℝ) - Polynomial.X ^ r) * ((1 / 2 : ℝ) • ∑ d ∈ Finset.range k, (halfOnePlus r) ^ d) =
      ((1 : Polynomial ℝ) - halfOnePlus r) * ∑ d ∈ Finset.range k, (halfOnePlus r) ^ d := by
    rw [mul_smul_comm, ← smul_mul_assoc]
    congr 1
    unfold halfOnePlus
    ext n; simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]; split_ifs <;> ring
  rw [h1]
  have hgeom : ∀ (a : Polynomial ℝ) (n : ℕ),
      (1 - a) * ∑ d ∈ Finset.range n, a ^ d = 1 - a ^ n := by
    intro a n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
      ring
  exact hgeom (halfOnePlus r) k

private lemma polyL1_one_sub_mul_auxPoly_le (k L r : ℕ) :
    polyL1 (((1 : Polynomial ℝ) - Polynomial.X ^ L) * auxPoly k r) ≤ (k : ℝ) := by
  have hhalf : polyL1 (halfOnePlus r) ≤ 1 := by
    unfold halfOnePlus
    rw [polyL1_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hadd := (polyL1_add_le 1 ((Polynomial.X : Polynomial ℝ) ^ r))
    rw [polyL1_one, polyL1_X_pow] at hadd
    linarith
  have haux : polyL1 (auxPoly k r) ≤ (k : ℝ) / 2 := by
    unfold auxPoly
    rw [polyL1_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hs : polyL1 (∑ d ∈ Finset.range k, (halfOnePlus r) ^ d) ≤ (k : ℝ) := by
      calc polyL1 (∑ d ∈ Finset.range k, (halfOnePlus r) ^ d)
          ≤ ∑ d ∈ Finset.range k, polyL1 ((halfOnePlus r) ^ d) := polyL1_finset_sum_le _ _
        _ ≤ ∑ _d ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun d _ =>
            (polyL1_pow_le _ d).trans (pow_le_one₀ (polyL1_nonneg _) hhalf)
        _ = (k : ℝ) := by simp
    linarith
  have hsub : polyL1 ((1 : Polynomial ℝ) - Polynomial.X ^ L) ≤ 2 := by
    have h := polyL1_sub_le 1 ((Polynomial.X : Polynomial ℝ) ^ L)
    rw [polyL1_one, polyL1_X_pow] at h; linarith
  calc polyL1 (((1 : Polynomial ℝ) - Polynomial.X ^ L) * auxPoly k r)
      ≤ polyL1 ((1 : Polynomial ℝ) - Polynomial.X ^ L) * polyL1 (auxPoly k r) := polyL1_mul_le _ _
    _ ≤ 2 * ((k : ℝ) / 2) := mul_le_mul hsub haux (polyL1_nonneg _) (by positivity)
    _ = (k : ℝ) := by ring

private lemma bPoly_dyadic_decomp (k m : ℕ) :
    bPoly (2 ^ m) =
      bPoly (2 ^ m) ^ (k + 1) +
        ∑ j ∈ Finset.range m,
          (((2 : ℝ) ^ j) / ((2 : ℝ) ^ m)) •
            ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
              bPoly (2 ^ j) ^ (k + 1)) := by
  have hterm : ∀ j ∈ Finset.range m,
      (((2 : ℝ) ^ j) / ((2 : ℝ) ^ m)) •
        ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
          bPoly (2 ^ j) ^ (k + 1)) =
      bPoly (2 ^ m) * (bPoly (2 ^ j) ^ k - bPoly (2 ^ (j + 1)) ^ k) := by
    intro j hj
    have hjm : j ≤ m := by rw [Finset.mem_range] at hj; omega
    have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    rw [hpow2, bPoly_two_mul, mul_pow]
    have hfact : bPoly (2 ^ j) ^ k - halfOnePlus (2 ^ j) ^ k * bPoly (2 ^ j) ^ k =
        (1 - halfOnePlus (2 ^ j) ^ k) * bPoly (2 ^ j) ^ k := by ring
    rw [hfact, ← one_sub_X_pow_mul_auxPoly k (2 ^ j)]
    have hrearr : bPoly (2 ^ m) * ((1 - Polynomial.X ^ (2 ^ j)) * auxPoly k (2 ^ j) * bPoly (2 ^ j) ^ k) =
        (((1 - Polynomial.X ^ (2 ^ j)) * bPoly (2 ^ m)) * auxPoly k (2 ^ j)) * bPoly (2 ^ j) ^ k := by
      ring
    rw [hrearr, one_sub_X_pow_mul_bPoly hjm, smul_mul_assoc, smul_mul_assoc]
    congr 1
    rw [pow_succ]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have htele : ∑ j ∈ Finset.range m, (bPoly (2 ^ j) ^ k - bPoly (2 ^ (j + 1)) ^ k) =
      bPoly (2 ^ 0) ^ k - bPoly (2 ^ m) ^ k := by
    clear hterm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; ring
  rw [htele, pow_zero, bPoly_one, one_pow, mul_sub, mul_one, ← pow_succ']
  ring

private lemma polyAvg_bPoly_pow_eq_convolved {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ) (s r : ℕ) (hr : 1 ≤ r) (x : X) :
    let g : ℕ → X → ℂ := fun n y => ∏ i : Fin k, f i (autoPow (T i) (n : ℤ) y)
    polyAvg g s (bPoly r ^ (k + 1)) x = convolvedAvg T f s r x := by
  intro g
  have hr0 : r ≠ 0 := by omega
  unfold bPoly convolvedAvg
  simp only [hr0, ↓reduceIte]
  rw [smul_pow, polyAvg_smul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast, inv_pow]
  congr 1
  have hpow : ∀ (n : ℕ) (c : ℕ),
      polyAvg g c ((∑ t ∈ Finset.range r, (Polynomial.X : Polynomial ℝ) ^ t) ^ n) x =
        ∑ a : Fin n → Fin r, g (c + ∑ j : Fin n, (a j).1) x := by
    intro n
    induction n with
    | zero =>
      intro c; simp only [pow_zero, Fintype.sum_unique, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]
      simpa using polyAvg_X_pow g c 0 x
    | succ n ih =>
      intro c
      rw [pow_succ', Finset.sum_mul, polyAvg_finset_sum]
      have h1 : ∑ t ∈ Finset.range r, polyAvg g c ((Polynomial.X : Polynomial ℝ) ^ t *
          (∑ u ∈ Finset.range r, (Polynomial.X : Polynomial ℝ) ^ u) ^ n) x =
        ∑ v : Fin r, ∑ a : Fin n → Fin r, g (c + v.1 + ∑ j : Fin n, (a j).1) x := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => polyAvg g c ((Polynomial.X : Polynomial ℝ) ^ t *
          (∑ u ∈ Finset.range r, (Polynomial.X : Polynomial ℝ) ^ u) ^ n) x) r]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [polyAvg_X_pow_mul, ih (c + v.1)]
      rw [h1]
      symm
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_nbij (fun a : Fin (n + 1) → Fin r => (a 0, fun j : Fin n => a j.succ)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a1 _ a2 _ heq
        funext j; refine Fin.cases ?_ ?_ j
        · exact congrArg Prod.fst heq
        · intro j'; exact congrFun (congrArg Prod.snd heq) j'
      · intro p _
        refine ⟨Fin.cons p.1 p.2, Finset.mem_univ _, ?_⟩
        ext
        · simp
        · simp
      · intro a _
        simp only [Fin.sum_univ_succ, Nat.add_assoc]
  rw [hpow (k + 1) s]
  rw [Finset.sum_comm]
  symm
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_nbij (fun p : Fin r × (Fin k → Fin r) => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p1 _ p2 _ heq
    refine Prod.ext ?_ ?_
    · have := congrFun heq 0; simpa using this
    · funext j; have := congrFun heq j.succ; simpa using this
  · intro a _
    refine ⟨(a 0, fun j => a j.succ), Finset.mem_univ _, ?_⟩
    funext j; refine Fin.cases ?_ ?_ j <;> simp
  · intro p _
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.add_assoc]; rfl

/-- **Sharp-interval polynomial decomposition (`L4612-L4628`):**
For any dyadic `L = 2^m` and any start `s : ℕ`, the interval mean
`L⁻¹ ∑_{t=0}^{L-1} ∏_i f_i(T_i^{s + t} x)` has `L^2` norm bounded by
`C_k * ∑_{j=0}^m (2^j / 2^m) * √(twoBoxProd hk μ T f (2^j))`. -/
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
  refine ⟨(k : ℝ), by exact_mod_cast (by omega : 0 < k), ?_⟩
  intro X _ μ _ T hT f hf_meas hf_bdd s m
  intro L
  let g : ℕ → X → ℂ := fun n x => ∏ i : Fin k, f i (autoPow (T i) (n : ℤ) x)
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    Finset.measurable_prod _ fun i _ => (hf_meas i).comp (autoPow (T i) _).measurable
  have hg_bdd : ∀ n x, ‖g n x‖ ≤ 1 := fun n x => by
    dsimp only [g]; rw [norm_prod]
    exact prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) (fun i _ => hf_bdd i _)
  -- Helper: L2 triangle inequality for bounded measurable complex functions
  have hl2_add : ∀ (u v : X → ℂ), Measurable u → Measurable v →
      (∃ M, ∀ x, ‖u x‖ ≤ M) → (∃ M, ∀ x, ‖v x‖ ≤ M) →
      Real.sqrt (∫ x, ‖u x + v x‖ ^ 2 ∂μ) ≤
        Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
    intro u v hu hv ⟨Mu, hMu⟩ ⟨Mv, hMv⟩
    have hu2 : Integrable (fun x => ‖u x‖ ^ 2) μ := by
      refine Integrable.of_bound (hu.norm.pow_const 2).aestronglyMeasurable (Mu ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hMu x) 2
    have hv2 : Integrable (fun x => ‖v x‖ ^ 2) μ := by
      refine Integrable.of_bound (hv.norm.pow_const 2).aestronglyMeasurable (Mv ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hMv x) 2
    have huv : Integrable (fun x => ‖u x‖ * ‖v x‖) μ := by
      refine Integrable.of_bound (hu.norm.mul hv.norm).aestronglyMeasurable (Mu * Mv) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (hMu x) (hMv x) (norm_nonneg _) ((norm_nonneg (u x)).trans (hMu x))
    have huv2 : Integrable (fun x => ‖u x + v x‖ ^ 2) μ := by
      refine Integrable.of_bound ((hu.add hv).norm.pow_const 2).aestronglyMeasurable ((Mu + Mv) ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (hMu x) (hMv x))) 2
    have hcs := integral_mul_le_sqrt_mul_sqrt (fun x => ‖u x‖) (fun x => ‖v x‖) hu2 hv2 huv
    have hpt : ∀ x, ‖u x + v x‖ ^ 2 ≤ ‖u x‖ ^ 2 + (2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) := by
      intro x; have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (v x)) 2; linarith
    have hint_le : ∫ x, ‖u x + v x‖ ^ 2 ∂μ ≤
        (∫ x, ‖u x‖ ^ 2 ∂μ) + (2 * (∫ x, ‖u x‖ * ‖v x‖ ∂μ) + (∫ x, ‖v x‖ ^ 2 ∂μ)) := by
      have ha1 := integral_add hu2 ((huv.const_mul 2).add hv2)
      have ha2 := integral_add (huv.const_mul 2) hv2
      have hmono := integral_mono huv2 (hu2.add ((huv.const_mul 2).add hv2)) hpt
      calc ∫ x, ‖u x + v x‖ ^ 2 ∂μ
          ≤ ∫ x, (‖u x‖ ^ 2 + (2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2)) ∂μ := hmono
        _ = (∫ x, ‖u x‖ ^ 2 ∂μ) + (2 * (∫ x, ‖u x‖ * ‖v x‖ ∂μ) + (∫ x, ‖v x‖ ^ 2 ∂μ)) := by
            dsimp only [Pi.add_apply] at ha1 ha2
            rw [ha1, ha2, integral_const_mul]
    have hnn_u : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hnn_v : 0 ≤ ∫ x, ‖v x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hsq_le : ∫ x, ‖u x + v x‖ ^ 2 ∂μ ≤
        (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) ^ 2 := by
      have hsq_rhs : (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) ^ 2 =
          (∫ x, ‖u x‖ ^ 2 ∂μ) + 2 * (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) +
            (∫ x, ‖v x‖ ^ 2 ∂μ) := by
        rw [add_sq, Real.sq_sqrt hnn_u, Real.sq_sqrt hnn_v]; ring
      linarith
    calc Real.sqrt (∫ x, ‖u x + v x‖ ^ 2 ∂μ)
        ≤ Real.sqrt ((Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hl2_sum : ∀ {ι : Type} (t : Finset ι) (u : ι → X → ℂ),
      (∀ i ∈ t, Measurable (u i)) → (∀ i ∈ t, ∃ M, ∀ x, ‖u i x‖ ≤ M) →
      Real.sqrt (∫ x, ‖∑ i ∈ t, u i x‖ ^ 2 ∂μ) ≤ ∑ i ∈ t, Real.sqrt (∫ x, ‖u i x‖ ^ 2 ∂μ) := by
    intro ι t u hmeas hbdd
    classical
    induction t using Finset.induction with
    | empty =>
      have h0 : (fun x => ∑ i ∈ (∅ : Finset ι), u i x) = fun _ => 0 := by funext x; simp
      simp [h0]
    | @insert a t ha ih =>
      have hfun : ∀ x, ∑ i ∈ insert a t, u i x = u a x + ∑ i ∈ t, u i x := fun x =>
        Finset.sum_insert ha
      have hmeas_rest : Measurable (fun x => ∑ i ∈ t, u i x) :=
        Finset.measurable_sum t fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
      have hbdd_rest : ∃ M, ∀ x, ‖∑ i ∈ t, u i x‖ ≤ M := by
        choose M hM using fun i : {i // i ∈ t} => hbdd i.1 (Finset.mem_insert_of_mem i.2)
        refine ⟨∑ i ∈ t.attach, M i, fun x => ?_⟩
        calc ‖∑ i ∈ t, u i x‖ ≤ ∑ i ∈ t, ‖u i x‖ := norm_sum_le _ _
          _ = ∑ i ∈ t.attach, ‖u i.1 x‖ := (Finset.sum_attach t (fun i => ‖u i x‖)).symm
          _ ≤ ∑ i ∈ t.attach, M i := Finset.sum_le_sum fun i _ => hM i x
      simp_rw [hfun]
      rw [Finset.sum_insert ha]
      exact (hl2_add (u a) (fun x => ∑ i ∈ t, u i x) (hmeas a (Finset.mem_insert_self a t))
        hmeas_rest (hbdd a (Finset.mem_insert_self a t)) hbdd_rest).trans
        (add_le_add le_rfl (ih (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
          (fun i hi => hbdd i (Finset.mem_insert_of_mem hi))))
  -- Measurability and boundedness of `polyAvg g c P`
  have hpoly_meas : ∀ (c : ℕ) (P : Polynomial ℝ), Measurable (polyAvg g c P) := fun c P => by
    unfold polyAvg Polynomial.sum
    exact Finset.measurable_sum _ fun d _ => measurable_const.mul (hg_meas (c + d))
  have hpoly_bdd : ∀ (c : ℕ) (P : Polynomial ℝ), ∃ M, ∀ x, ‖polyAvg g c P x‖ ≤ M := fun c P => by
    refine ⟨polyL1 P, fun x => ?_⟩
    unfold polyAvg Polynomial.sum polyL1
    calc ‖∑ d ∈ P.support, (P.coeff d : ℂ) * g (c + d) x‖
        ≤ ∑ d ∈ P.support, ‖(P.coeff d : ℂ) * g (c + d) x‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ P.support, |P.coeff d| := Finset.sum_le_sum fun d _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |P.coeff d| * ‖g (c + d) x‖ ≤ |P.coeff d| * 1 :=
                mul_le_mul_of_nonneg_left (hg_bdd _ x) (abs_nonneg _)
            _ = |P.coeff d| := mul_one _
  -- Scalar scaling of L2 norm
  have hl2_cmul : ∀ (a : ℝ) (u : X → ℂ),
      Real.sqrt (∫ x, ‖(a : ℂ) * u x‖ ^ 2 ∂μ) = |a| * Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) := by
    intro a u
    have h1 : (fun x => ‖(a : ℂ) * u x‖ ^ 2) = fun x => a ^ 2 * ‖u x‖ ^ 2 := by
      funext x; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, integral_const_mul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  -- Bound `polyAvg g s (P * bPoly r ^ (k + 1))` by `polyL1 P * √(twoBoxProd r)`
  have hl2_mul_conv : ∀ (P : Polynomial ℝ) (r : ℕ) (hr : 1 ≤ r),
      Real.sqrt (∫ x, ‖polyAvg g s (P * bPoly r ^ (k + 1)) x‖ ^ 2 ∂μ) ≤
        polyL1 P * Real.sqrt (twoBoxProd hk μ T f r) := by
    intro P r hr
    have hfun : ∀ x, polyAvg g s (P * bPoly r ^ (k + 1)) x =
        ∑ d ∈ P.support, (P.coeff d : ℂ) * convolvedAvg T f (s + d) r x := by
      intro x
      rw [polyAvg_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [polyAvg_bPoly_pow_eq_convolved T f (s + d) r hr x]
    simp_rw [hfun]
    have hconv_meas : ∀ d, Measurable (fun x => (P.coeff d : ℂ) * convolvedAvg T f (s + d) r x) := by
      intro d
      have heq : (fun x => (P.coeff d : ℂ) * convolvedAvg T f (s + d) r x) =
          fun x => (P.coeff d : ℂ) * polyAvg g (s + d) (bPoly r ^ (k + 1)) x := by
        funext x; rw [polyAvg_bPoly_pow_eq_convolved T f (s + d) r hr x]
      rw [heq]; exact measurable_const.mul (hpoly_meas _ _)
    have hconv_bdd : ∀ d, ∃ M, ∀ x, ‖(P.coeff d : ℂ) * convolvedAvg T f (s + d) r x‖ ≤ M := by
      intro d
      obtain ⟨M, hM⟩ := hpoly_bdd (s + d) (bPoly r ^ (k + 1))
      refine ⟨|P.coeff d| * M, fun x => ?_⟩
      rw [← polyAvg_bPoly_pow_eq_convolved T f (s + d) r hr x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
    calc Real.sqrt (∫ x, ‖∑ d ∈ P.support, (P.coeff d : ℂ) * convolvedAvg T f (s + d) r x‖ ^ 2 ∂μ)
        ≤ ∑ d ∈ P.support, Real.sqrt (∫ x, ‖(P.coeff d : ℂ) * convolvedAvg T f (s + d) r x‖ ^ 2 ∂μ) :=
          hl2_sum P.support _ (fun d _ => hconv_meas d) (fun d _ => hconv_bdd d)
      _ = ∑ d ∈ P.support, |P.coeff d| * Real.sqrt (∫ x, ‖convolvedAvg T f (s + d) r x‖ ^ 2 ∂μ) := by
          refine Finset.sum_congr rfl fun d _ => hl2_cmul (P.coeff d) _
      _ ≤ ∑ d ∈ P.support, |P.coeff d| * Real.sqrt (twoBoxProd hk μ T f r) :=
          Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (convolved_avg_l2_bound hk T hT f hf_meas hf_bdd (s + d) r hr)) (abs_nonneg _)
      _ = polyL1 P * Real.sqrt (twoBoxProd hk μ T f r) := by
          rw [← Finset.sum_mul]; rfl
  -- Identify the interval mean with `polyAvg g s (bPoly L)`
  have hinterv_eq : ∀ x, ((L : ℂ)⁻¹) * ∑ t ∈ Finset.range L,
      ∏ i : Fin k, f i (autoPow (T i) ((s + t : ℕ) : ℤ) x) = polyAvg g s (bPoly L) x := by
    intro x
    unfold bPoly
    rw [polyAvg_smul, polyAvg_finset_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    refine Finset.sum_congr rfl fun t _ => (polyAvg_X_pow g s t x).symm
  simp_rw [hinterv_eq]
  -- Apply `bPoly_dyadic_decomp`
  have hdecomp : ∀ x, polyAvg g s (bPoly L) x =
      polyAvg g s (bPoly (2 ^ m) ^ (k + 1)) x +
        ∑ j ∈ Finset.range m,
          (((2 : ℝ) ^ j / (2 : ℝ) ^ m : ℝ) : ℂ) *
            polyAvg g s ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
              bPoly (2 ^ j) ^ (k + 1)) x := by
    intro x
    dsimp only [L]
    conv_lhs => rw [bPoly_dyadic_decomp k m]
    rw [polyAvg_add, polyAvg_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => polyAvg_smul g s _ _ x
  simp_rw [hdecomp]
  have hmeas_sum : Measurable (fun x => ∑ j ∈ Finset.range m,
      (((2 : ℝ) ^ j / (2 : ℝ) ^ m : ℝ) : ℂ) *
        polyAvg g s ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
          bPoly (2 ^ j) ^ (k + 1)) x) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hpoly_meas _ _)
  have hbdd_sum : ∃ M, ∀ x, ‖∑ j ∈ Finset.range m,
      (((2 : ℝ) ^ j / (2 : ℝ) ^ m : ℝ) : ℂ) *
        polyAvg g s ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
          bPoly (2 ^ j) ^ (k + 1)) x‖ ≤ M := by
    choose M hM using fun j : ℕ => hpoly_bdd s
      ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) * bPoly (2 ^ j) ^ (k + 1))
    refine ⟨∑ j ∈ Finset.range m, ((2 : ℝ) ^ j / (2 : ℝ) ^ m) * M j, fun x => ?_⟩
    calc ‖∑ j ∈ Finset.range m, _‖
        ≤ ∑ j ∈ Finset.range m, ‖(((2 : ℝ) ^ j / (2 : ℝ) ^ m : ℝ) : ℂ) * _‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, ((2 : ℝ) ^ j / (2 : ℝ) ^ m) * M j := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hM j x) (by positivity)
  have h1 := hl2_add (polyAvg g s (bPoly (2 ^ m) ^ (k + 1))) _
    (hpoly_meas s (bPoly (2 ^ m) ^ (k + 1))) hmeas_sum
    (hpoly_bdd s (bPoly (2 ^ m) ^ (k + 1))) hbdd_sum
  have h2 := hl2_sum (Finset.range m)
    (fun j x => (((2 : ℝ) ^ j / (2 : ℝ) ^ m : ℝ) : ℂ) *
      polyAvg g s ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
        bPoly (2 ^ j) ^ (k + 1)) x)
    (fun j _ => measurable_const.mul (hpoly_meas _ _))
    (fun j _ => by
      obtain ⟨M, hM⟩ := hpoly_bdd s
        ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) * bPoly (2 ^ j) ^ (k + 1))
      exact ⟨((2 : ℝ) ^ j / (2 : ℝ) ^ m) * M, fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hM x) (by positivity)⟩)
  have hmain_term : Real.sqrt (∫ x, ‖polyAvg g s (bPoly (2 ^ m) ^ (k + 1)) x‖ ^ 2 ∂μ) ≤
      (k : ℝ) * (((2 : ℝ) ^ m / (L : ℝ)) * Real.sqrt (twoBoxProd hk μ T f (2 ^ m))) := by
    have hEq : ∀ x, polyAvg g s (bPoly (2 ^ m) ^ (k + 1)) x = convolvedAvg T f s (2 ^ m) x := fun x =>
      polyAvg_bPoly_pow_eq_convolved T f s (2 ^ m) Nat.one_le_two_pow x
    simp_rw [hEq]
    have hconv := Real.sqrt_le_sqrt (convolved_avg_l2_bound hk T hT f hf_meas hf_bdd s (2 ^ m) Nat.one_le_two_pow)
    have hdiv : (2 : ℝ) ^ m / (L : ℝ) = 1 := by
      dsimp only [L]; push_cast; exact div_self (by positivity)
    rw [hdiv, one_mul]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact hconv.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hk1)
  have htail_terms : ∑ j ∈ Finset.range m,
      Real.sqrt (∫ x, ‖(((2 : ℝ) ^ j / (2 : ℝ) ^ m : ℝ) : ℂ) *
        polyAvg g s ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
          bPoly (2 ^ j) ^ (k + 1)) x‖ ^ 2 ∂μ) ≤
      (k : ℝ) * ∑ j ∈ Finset.range m,
        (((2 : ℝ) ^ j) / (L : ℝ)) * Real.sqrt (twoBoxProd hk μ T f (2 ^ j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hl2_cmul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j / (2 : ℝ) ^ m)]
    have hLcast : (L : ℝ) = (2 : ℝ) ^ m := by dsimp only [L]; push_cast; rfl
    rw [hLcast]
    calc ((2 : ℝ) ^ j / (2 : ℝ) ^ m) *
          Real.sqrt (∫ x, ‖polyAvg g s ((((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
            bPoly (2 ^ j) ^ (k + 1)) x‖ ^ 2 ∂μ)
        ≤ ((2 : ℝ) ^ j / (2 : ℝ) ^ m) *
            (polyL1 (((1 : Polynomial ℝ) - Polynomial.X ^ (2 ^ m)) * auxPoly k (2 ^ j)) *
              Real.sqrt (twoBoxProd hk μ T f (2 ^ j))) :=
          mul_le_mul_of_nonneg_left (hl2_mul_conv _ (2 ^ j) Nat.one_le_two_pow) (by positivity)
      _ ≤ ((2 : ℝ) ^ j / (2 : ℝ) ^ m) * ((k : ℝ) * Real.sqrt (twoBoxProd hk μ T f (2 ^ j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (polyL1_one_sub_mul_auxPoly_le k (2 ^ m) (2 ^ j)) (Real.sqrt_nonneg _)) (by positivity)
      _ = (k : ℝ) * (((2 : ℝ) ^ j / (2 : ℝ) ^ m) * Real.sqrt (twoBoxProd hk μ T f (2 ^ j))) := by ring
  calc Real.sqrt (∫ x, ‖polyAvg g s (bPoly (2 ^ m) ^ (k + 1)) x + _‖ ^ 2 ∂μ)
      ≤ Real.sqrt (∫ x, ‖polyAvg g s (bPoly (2 ^ m) ^ (k + 1)) x‖ ^ 2 ∂μ) +
          Real.sqrt (∫ x, ‖∑ j ∈ Finset.range m, _‖ ^ 2 ∂μ) := h1
    _ ≤ (k : ℝ) * (((2 : ℝ) ^ m / (L : ℝ)) * Real.sqrt (twoBoxProd hk μ T f (2 ^ m))) +
          (k : ℝ) * ∑ j ∈ Finset.range m,
            (((2 : ℝ) ^ j) / (L : ℝ)) * Real.sqrt (twoBoxProd hk μ T f (2 ^ j)) :=
        add_le_add hmain_term (h2.trans htail_terms)
    _ = (k : ℝ) * ∑ j ∈ Finset.range (m + 1),
          (((2 : ℝ) ^ j) / (L : ℝ)) * Real.sqrt (twoBoxProd hk μ T f (2 ^ j)) := by
        rw [Finset.sum_range_succ]; ring

/-! ### Dyadic variation decomposition, `BE:Theorem 6`, and Headline Intro Theorem 4 (`thm:introbox`) -/

/-- The dyadic block `[b * 2^ℓ, (b + 1) * 2^ℓ)` as a finite set of naturals. -/
private def blockIco (ℓ b : ℕ) : Finset ℕ :=
  Finset.Ico (b * 2 ^ ℓ) ((b + 1) * 2 ^ ℓ)

private lemma blockIco_nonempty (ℓ b : ℕ) : (blockIco ℓ b).Nonempty :=
  ⟨b * 2 ^ ℓ, Finset.mem_Ico.mpr ⟨le_rfl, by have h := Nat.one_le_two_pow (n := ℓ); nlinarith⟩⟩

private lemma blockIco_shift (h ℓ b : ℕ) (hℓ : ℓ < h) :
    blockIco ℓ (b + 2 ^ (h - ℓ)) = (blockIco ℓ b).map ⟨(· + 2 ^ h), add_left_injective _⟩ := by
  ext x
  simp only [blockIco, Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
  have hpow : 2 ^ (h - ℓ) * 2 ^ ℓ = 2 ^ h := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hℓ)]
  constructor
  · intro ⟨h1, h2⟩
    have hx1 : 2 ^ h ≤ x := by nlinarith
    refine ⟨x - 2 ^ h, ⟨?_, ?_⟩, Nat.sub_add_cancel hx1⟩
    · have : (b + 2 ^ (h - ℓ)) * 2 ^ ℓ = b * 2 ^ ℓ + 2 ^ h := by rw [add_mul, hpow]
      omega
    · have : (b + 2 ^ (h - ℓ) + 1) * 2 ^ ℓ = (b + 1) * 2 ^ ℓ + 2 ^ h := by
        calc (b + 2 ^ (h - ℓ) + 1) * 2 ^ ℓ = (b + 1) * 2 ^ ℓ + 2 ^ (h - ℓ) * 2 ^ ℓ := by ring
          _ = (b + 1) * 2 ^ ℓ + 2 ^ h := by rw [hpow]
      omega
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have h1 : (b + 2 ^ (h - ℓ)) * 2 ^ ℓ = b * 2 ^ ℓ + 2 ^ h := by rw [add_mul, hpow]
    have h2 : (b + 2 ^ (h - ℓ) + 1) * 2 ^ ℓ = (b + 1) * 2 ^ ℓ + 2 ^ h := by
      calc (b + 2 ^ (h - ℓ) + 1) * 2 ^ ℓ = (b + 1) * 2 ^ ℓ + 2 ^ (h - ℓ) * 2 ^ ℓ := by ring
        _ = (b + 1) * 2 ^ ℓ + 2 ^ h := by rw [hpow]
    omega

/-- Dyadic decomposition of any prefix `[0, v) ⊆ [0, 2^h)` with at most 1 block per level `ℓ < h`. -/
private lemma exists_dyadic_prefix :
    ∀ (h v : ℕ), v < 2 ^ h →
      ∃ U : Finset (ℕ × ℕ),
        (∀ p ∈ U, p.1 < h ∧ p.2 < 2 ^ (h - p.1)) ∧
        (∀ p ∈ U, blockIco p.1 p.2 ⊆ Finset.Ico 0 v) ∧
        (∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint (blockIco p.1 p.2) (blockIco q.1 q.2)) ∧
        U.biUnion (fun p => blockIco p.1 p.2) = Finset.Ico 0 v ∧
        (∀ ℓ < h, (U.filter (fun p => p.1 = ℓ)).card ≤ 1)
  | 0, v, hv => by
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    exact ⟨∅, by simp, by simp, by simp, by simp, by intro ℓ hℓ; omega⟩
  | h + 1, v, hv => by
    by_cases hlt : v < 2 ^ h
    · obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := exists_dyadic_prefix h v hlt
      refine ⟨U, ?_, hU2, hU3, hU4, ?_⟩
      · intro p hp
        obtain ⟨hp1, hp2⟩ := hU1 p hp
        refine ⟨by omega, lt_of_lt_of_le hp2 (Nat.pow_le_pow_right (by omega) (by omega))⟩
      · intro ℓ hℓ
        by_cases hℓh : ℓ < h
        · exact hU5 ℓ hℓh
        · have hemp : U.filter (fun p => p.1 = ℓ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro p hp; have := (hU1 p hp).1; omega
          simp [hemp]
    · have hv_sub : v - 2 ^ h < 2 ^ h := by rw [pow_succ'] at hv; omega
      obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := exists_dyadic_prefix h (v - 2 ^ h) hv_sub
      let sh : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + 2 ^ (h - p.1))
      have hsh_inj : Function.Injective sh := by
        intro p q hpq
        have h1 : p.1 = q.1 := by simpa [sh] using congrArg Prod.fst hpq
        have h2 : p.2 + 2 ^ (h - p.1) = q.2 + 2 ^ (h - q.1) := by simpa [sh] using congrArg Prod.snd hpq
        rw [h1] at h2
        exact Prod.ext h1 (Nat.add_right_cancel h2)
      let U' : Finset (ℕ × ℕ) := insert (h, 0) (U.image sh)
      have hnotmem : (h, 0) ∉ U.image sh := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨p, hp, heq⟩
        have h1 : p.1 = h := by simpa [sh] using congrArg Prod.fst heq
        have := (hU1 p hp).1; omega
      refine ⟨U', ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hm
        · exact ⟨Nat.lt_succ_self h, by simp⟩
        · rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
          obtain ⟨hq1, hq2⟩ := hU1 q hq
          dsimp only [sh]
          refine ⟨by omega, ?_⟩
          have hsub : h + 1 - q.1 = (h - q.1) + 1 := by omega
          rw [hsub, pow_succ']; omega
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hm
        · intro x hx; simp only [blockIco, zero_mul, zero_add, one_mul, Finset.mem_Ico] at hx ⊢
          omega
        · rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
          intro x hx
          dsimp only [sh] at hx
          rw [blockIco_shift h q.1 q.2 (hU1 q hq).1] at hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hy' := Finset.mem_Ico.mp (hU2 q hq hy)
          simp only [Function.Embedding.coeFn_mk, Finset.mem_Ico]; omega
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hmp <;> rcases Finset.mem_insert.mp hq with rfl | hmq
        · exact absurd rfl hpq
        · rcases Finset.mem_image.mp hmq with ⟨q0, hq0, rfl⟩
          rw [Finset.disjoint_left]; intro x hx1 hx2
          dsimp only [sh] at hx2
          rw [blockIco_shift h q0.1 q0.2 (hU1 q0 hq0).1] at hx2
          rcases Finset.mem_map.mp hx2 with ⟨y, _, rfl⟩
          simp only [blockIco, zero_mul, zero_add, one_mul, Finset.mem_Ico,
            Function.Embedding.coeFn_mk] at hx1
          omega
        · rcases Finset.mem_image.mp hmp with ⟨p0, hp0, rfl⟩
          rw [Finset.disjoint_left]; intro x hx1 hx2
          dsimp only [sh] at hx1
          rw [blockIco_shift h p0.1 p0.2 (hU1 p0 hp0).1] at hx1
          rcases Finset.mem_map.mp hx1 with ⟨y, _, rfl⟩
          simp only [blockIco, zero_mul, zero_add, one_mul, Finset.mem_Ico,
            Function.Embedding.coeFn_mk] at hx2
          omega
        · rcases Finset.mem_image.mp hmp with ⟨p0, hp0, rfl⟩
          rcases Finset.mem_image.mp hmq with ⟨q0, hq0, rfl⟩
          have hne0 : p0 ≠ q0 := fun heq => hpq (by rw [heq])
          rw [Finset.disjoint_left]; intro x hx1 hx2
          dsimp only [sh] at hx1 hx2
          rw [blockIco_shift h p0.1 p0.2 (hU1 p0 hp0).1] at hx1
          rw [blockIco_shift h q0.1 q0.2 (hU1 q0 hq0).1] at hx2
          rcases Finset.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩
          rcases Finset.mem_map.mp hx2 with ⟨y2, hy2, heqy⟩
          have hy12 : y1 = y2 := by simp at heqy; omega
          subst hy12
          exact Finset.disjoint_left.mp (hU3 p0 hp0 q0 hq0 hne0) hy1 hy2
      · ext x
        simp only [U', Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico,
          zero_le, true_and]
        constructor
        · rintro ⟨p, rfl | ⟨q, hq, rfl⟩, hx⟩
          · simp only [blockIco, zero_mul, zero_add, one_mul, Finset.mem_Ico] at hx; omega
          · dsimp only [sh] at hx
            rw [blockIco_shift h q.1 q.2 (hU1 q hq).1] at hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            have hy' := Finset.mem_Ico.mp (hU2 q hq hy); simp; omega
        · intro hx
          by_cases hxh : x < 2 ^ h
          · exact ⟨(h, 0), Or.inl rfl, by simp [blockIco, hxh]⟩
          · have hmem : x - 2 ^ h ∈ Finset.Ico 0 (v - 2 ^ h) := by
              simp only [Finset.mem_Ico]; omega
            rw [← hU4] at hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨q, hq, hxq⟩
            refine ⟨sh q, Or.inr ⟨q, hq, rfl⟩, ?_⟩
            dsimp only [sh]
            rw [blockIco_shift h q.1 q.2 (hU1 q hq).1, Finset.mem_map]
            exact ⟨x - 2 ^ h, hxq, by simp; omega⟩
      · intro ℓ hℓ
        by_cases hℓh : ℓ = h
        · rw [hℓh]
          have hfilt : U'.filter (fun p => p.1 = h) = {(h, 0)} := by
            ext p; simp only [U', Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨q, hq, rfl⟩, hp1⟩
              · rfl
              · have := (hU1 q hq).1; dsimp only [sh] at hp1; omega
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [hfilt, Finset.card_singleton]
        · have hℓlt : ℓ < h := by omega
          have hfilt : U'.filter (fun p => p.1 = ℓ) = (U.filter (fun q => q.1 = ℓ)).image sh := by
            ext p; simp only [U', Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨rfl | ⟨q, hq, rfl⟩, hp1⟩
              · exact absurd hp1.symm hℓh
              · exact ⟨q, ⟨hq, hp1⟩, rfl⟩
            · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
              exact ⟨Or.inr ⟨q, hq, rfl⟩, hq1⟩
          rw [hfilt, Finset.card_image_of_injective _ hsh_inj]
          exact hU5 ℓ hℓlt

/-- Dyadic decomposition of any suffix `[u, 2^h)` (`0 < u ≤ 2^h`) with at most 1 block per level `ℓ < h`. -/
private lemma exists_dyadic_suffix :
    ∀ (h u : ℕ), 0 < u → u ≤ 2 ^ h →
      ∃ U : Finset (ℕ × ℕ),
        (∀ p ∈ U, p.1 < h ∧ p.2 < 2 ^ (h - p.1)) ∧
        (∀ p ∈ U, blockIco p.1 p.2 ⊆ Finset.Ico u (2 ^ h)) ∧
        (∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint (blockIco p.1 p.2) (blockIco q.1 q.2)) ∧
        U.biUnion (fun p => blockIco p.1 p.2) = Finset.Ico u (2 ^ h) ∧
        (∀ ℓ < h, (U.filter (fun p => p.1 = ℓ)).card ≤ 1)
  | 0, u, hu0, hu => by
    have hu1 : u = 1 := by simp at hu; omega
    subst hu1
    exact ⟨∅, by simp, by simp, by simp, by simp, by intro ℓ hℓ; omega⟩
  | h + 1, u, hu0, hu => by
    let sh : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + 2 ^ (h - p.1))
    have hsh_inj : Function.Injective sh := by
      intro p q hpq
      have h1 : p.1 = q.1 := by simpa [sh] using congrArg Prod.fst hpq
      have h2 : p.2 + 2 ^ (h - p.1) = q.2 + 2 ^ (h - q.1) := by simpa [sh] using congrArg Prod.snd hpq
      rw [h1] at h2
      exact Prod.ext h1 (Nat.add_right_cancel h2)
    by_cases hgt : 2 ^ h < u
    · have hu' : u - 2 ^ h ≤ 2 ^ h := by rw [pow_succ'] at hu; omega
      obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := exists_dyadic_suffix h (u - 2 ^ h) (by omega) hu'
      refine ⟨U.image sh, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        obtain ⟨hq1, hq2⟩ := hU1 q hq
        dsimp only [sh]
        refine ⟨by omega, ?_⟩
        have hsub : h + 1 - q.1 = (h - q.1) + 1 := by omega
        rw [hsub, pow_succ']; omega
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        intro x hx; dsimp only [sh] at hx
        rw [blockIco_shift h q.1 q.2 (hU1 q hq).1] at hx
        rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
        have hy' := Finset.mem_Ico.mp (hU2 q hq hy)
        simp only [Function.Embedding.coeFn_mk, Finset.mem_Ico, pow_succ']; omega
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨p0, hp0, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
        have hne0 : p0 ≠ q0 := fun heq => hpq (by rw [heq])
        rw [Finset.disjoint_left]; intro x hx1 hx2
        dsimp only [sh] at hx1 hx2
        rw [blockIco_shift h p0.1 p0.2 (hU1 p0 hp0).1] at hx1
        rw [blockIco_shift h q0.1 q0.2 (hU1 q0 hq0).1] at hx2
        rcases Finset.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨y2, hy2, heqy⟩
        have hy12 : y1 = y2 := by simp at heqy; omega
        subst hy12
        exact Finset.disjoint_left.mp (hU3 p0 hp0 q0 hq0 hne0) hy1 hy2
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, pow_succ']
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
          dsimp only [sh] at hx
          rw [blockIco_shift h q.1 q.2 (hU1 q hq).1] at hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hy' := Finset.mem_Ico.mp (hU2 q hq hy); simp; omega
        · intro ⟨hx1, hx2⟩
          have hmem : x - 2 ^ h ∈ Finset.Ico (u - 2 ^ h) (2 ^ h) := by
            simp only [Finset.mem_Ico]; omega
          rw [← hU4] at hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨q, hq, hxq⟩
          refine ⟨sh q, ⟨q, hq, rfl⟩, ?_⟩
          dsimp only [sh]
          rw [blockIco_shift h q.1 q.2 (hU1 q hq).1, Finset.mem_map]
          exact ⟨x - 2 ^ h, hxq, by simp; omega⟩
      · intro ℓ hℓ
        by_cases hℓh : ℓ < h
        · have hfilt : (U.image sh).filter (fun p => p.1 = ℓ) = (U.filter (fun q => q.1 = ℓ)).image sh := by
            ext p; simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨q, hq, rfl⟩, hp1⟩; exact ⟨q, ⟨hq, hp1⟩, rfl⟩
            · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hq1⟩
          rw [hfilt, Finset.card_image_of_injective _ hsh_inj]
          exact hU5 ℓ hℓh
        · have hemp : (U.image sh).filter (fun p => p.1 = ℓ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro p hp
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            have := (hU1 q hq).1; dsimp only [sh]; omega
          simp [hemp]
    · have hule : u ≤ 2 ^ h := by omega
      obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := exists_dyadic_suffix h u hu0 hule
      let U' : Finset (ℕ × ℕ) := insert (h, 1) U
      refine ⟨U', ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hm
        · refine ⟨Nat.lt_succ_self h, ?_⟩; simp
        · obtain ⟨hp1, hp2⟩ := hU1 p hm
          exact ⟨by omega, lt_of_lt_of_le hp2 (Nat.pow_le_pow_right (by omega) (by omega))⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hm
        · intro x hx
          simp only [blockIco, one_mul, Finset.mem_Ico, pow_succ'] at hx ⊢; omega
        · intro x hx
          have hx' := Finset.mem_Ico.mp (hU2 p hm hx)
          simp only [Finset.mem_Ico, pow_succ']; omega
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hmp <;> rcases Finset.mem_insert.mp hq with rfl | hmq
        · exact absurd rfl hpq
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have hx2' := Finset.mem_Ico.mp (hU2 q hmq hx2)
          simp only [blockIco, one_mul, Finset.mem_Ico] at hx1; omega
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have hx1' := Finset.mem_Ico.mp (hU2 p hmp hx1)
          simp only [blockIco, one_mul, Finset.mem_Ico] at hx2; omega
        · exact hU3 p hmp q hmq hpq
      · ext x
        simp only [U', Finset.mem_biUnion, Finset.mem_insert, Finset.mem_Ico, pow_succ']
        constructor
        · rintro ⟨p, rfl | hm, hx⟩
          · simp only [blockIco, one_mul, Finset.mem_Ico] at hx; omega
          · have hx' := Finset.mem_Ico.mp (hU2 p hm hx); omega
        · intro ⟨hx1, hx2⟩
          by_cases hxh : x < 2 ^ h
          · have hmem : x ∈ Finset.Ico u (2 ^ h) := Finset.mem_Ico.mpr ⟨hx1, hxh⟩
            rw [← hU4] at hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨q, hq, hxq⟩
            exact ⟨q, Or.inr hq, hxq⟩
          · exact ⟨(h, 1), Or.inl rfl, by simp only [blockIco, one_mul, Finset.mem_Ico]; omega⟩
      · intro ℓ hℓ
        by_cases hℓh : ℓ = h
        · rw [hℓh]
          have hfilt : U'.filter (fun p => p.1 = h) = {(h, 1)} := by
            ext p; simp only [U', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hm, hp1⟩
              · rfl
              · have := (hU1 p hm).1; omega
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [hfilt, Finset.card_singleton]
        · have hℓlt : ℓ < h := by omega
          have hfilt : U'.filter (fun p => p.1 = ℓ) = U.filter (fun p => p.1 = ℓ) := by
            ext p; simp only [U', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hm, hp1⟩
              · exact absurd hp1.symm hℓh
              · exact ⟨hm, hp1⟩
            · rintro ⟨hm, hp1⟩; exact ⟨Or.inr hm, hp1⟩
          rw [hfilt]; exact hU5 ℓ hℓlt

/-- Dyadic decomposition of any subinterval `[u, v) ⊆ [0, 2^h)` (`u ≤ v < 2^h`) into disjoint
dyadic blocks with at most 2 blocks per level `ℓ < h`. -/
private lemma exists_dyadic_decomp :
    ∀ (h u v : ℕ), u ≤ v → v < 2 ^ h →
      ∃ U : Finset (ℕ × ℕ),
        (∀ p ∈ U, p.1 < h ∧ p.2 < 2 ^ (h - p.1)) ∧
        (∀ p ∈ U, blockIco p.1 p.2 ⊆ Finset.Ico u v) ∧
        (∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint (blockIco p.1 p.2) (blockIco q.1 q.2)) ∧
        U.biUnion (fun p => blockIco p.1 p.2) = Finset.Ico u v ∧
        (∀ ℓ < h, (U.filter (fun p => p.1 = ℓ)).card ≤ 2)
  | 0, u, v, huv, hv => by
    have hv0 : v = 0 := by simp at hv; omega
    have hu0 : u = 0 := by omega
    subst hv0; subst hu0
    exact ⟨∅, by simp, by simp, by simp, by simp, by intro ℓ hℓ; omega⟩
  | h + 1, u, v, huv, hv => by
    let sh : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + 2 ^ (h - p.1))
    have hsh_inj : Function.Injective sh := by
      intro p q hpq
      have h1 : p.1 = q.1 := by simpa [sh] using congrArg Prod.fst hpq
      have h2 : p.2 + 2 ^ (h - p.1) = q.2 + 2 ^ (h - q.1) := by simpa [sh] using congrArg Prod.snd hpq
      rw [h1] at h2
      exact Prod.ext h1 (Nat.add_right_cancel h2)
    by_cases hv_left : v < 2 ^ h
    · obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := exists_dyadic_decomp h u v huv hv_left
      refine ⟨U, ?_, hU2, hU3, hU4, ?_⟩
      · intro p hp
        obtain ⟨hp1, hp2⟩ := hU1 p hp
        exact ⟨by omega, lt_of_lt_of_le hp2 (Nat.pow_le_pow_right (by omega) (by omega))⟩
      · intro ℓ hℓ
        by_cases hℓh : ℓ < h
        · exact hU5 ℓ hℓh
        · have hemp : U.filter (fun p => p.1 = ℓ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro p hp; have := (hU1 p hp).1; omega
          simp [hemp]
    · by_cases hu_right : 2 ^ h ≤ u
      · have hv' : v - 2 ^ h < 2 ^ h := by rw [pow_succ'] at hv; omega
        obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := exists_dyadic_decomp h (u - 2 ^ h) (v - 2 ^ h) (by omega) hv'
        refine ⟨U.image sh, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          obtain ⟨hq1, hq2⟩ := hU1 q hq
          dsimp only [sh]
          refine ⟨by omega, ?_⟩
          have hsub : h + 1 - q.1 = (h - q.1) + 1 := by omega
          rw [hsub, pow_succ']; omega
        · intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          intro x hx; dsimp only [sh] at hx
          rw [blockIco_shift h q.1 q.2 (hU1 q hq).1] at hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hy' := Finset.mem_Ico.mp (hU2 q hq hy)
          simp only [Function.Embedding.coeFn_mk, Finset.mem_Ico]; omega
        · intro p hp q hq hpq
          rcases Finset.mem_image.mp hp with ⟨p0, hp0, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
          have hne0 : p0 ≠ q0 := fun heq => hpq (by rw [heq])
          rw [Finset.disjoint_left]; intro x hx1 hx2
          dsimp only [sh] at hx1 hx2
          rw [blockIco_shift h p0.1 p0.2 (hU1 p0 hp0).1] at hx1
          rw [blockIco_shift h q0.1 q0.2 (hU1 q0 hq0).1] at hx2
          rcases Finset.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩
          rcases Finset.mem_map.mp hx2 with ⟨y2, hy2, heqy⟩
          have hy12 : y1 = y2 := by simp at heqy; omega
          subst hy12
          exact Finset.disjoint_left.mp (hU3 p0 hp0 q0 hq0 hne0) hy1 hy2
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
            dsimp only [sh] at hx
            rw [blockIco_shift h q.1 q.2 (hU1 q hq).1] at hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            have hy' := Finset.mem_Ico.mp (hU2 q hq hy); simp; omega
          · intro ⟨hx1, hx2⟩
            have hmem : x - 2 ^ h ∈ Finset.Ico (u - 2 ^ h) (v - 2 ^ h) := by
              simp only [Finset.mem_Ico]; omega
            rw [← hU4] at hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨q, hq, hxq⟩
            refine ⟨sh q, ⟨q, hq, rfl⟩, ?_⟩
            dsimp only [sh]
            rw [blockIco_shift h q.1 q.2 (hU1 q hq).1, Finset.mem_map]
            exact ⟨x - 2 ^ h, hxq, by simp; omega⟩
        · intro ℓ hℓ
          by_cases hℓh : ℓ < h
          · have hfilt : (U.image sh).filter (fun p => p.1 = ℓ) = (U.filter (fun q => q.1 = ℓ)).image sh := by
              ext p; simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨q, hq, rfl⟩, hp1⟩; exact ⟨q, ⟨hq, hp1⟩, rfl⟩
              · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hq1⟩
            rw [hfilt, Finset.card_image_of_injective _ hsh_inj]
            exact hU5 ℓ hℓh
          · have hemp : (U.image sh).filter (fun p => p.1 = ℓ) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro p hp
              rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
              have := (hU1 q hq).1; dsimp only [sh]; omega
            simp [hemp]
      · -- Crossing midpoint `2^h`: `u < 2^h ≤ v`
        by_cases hu0 : u = 0
        · subst hu0
          obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := exists_dyadic_prefix (h + 1) v hv
          exact ⟨U, hU1, hU2, hU3, hU4, fun ℓ hℓ => (hU5 ℓ hℓ).trans (by omega)⟩
        · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
          have hu_le : u ≤ 2 ^ h := by omega
          have hv' : v - 2 ^ h < 2 ^ h := by rw [pow_succ'] at hv; omega
          obtain ⟨UL, hUL1, hUL2, hUL3, hUL4, hUL5⟩ := exists_dyadic_suffix h u hu_pos hu_le
          obtain ⟨UR, hUR1, hUR2, hUR3, hUR4, hUR5⟩ := exists_dyadic_prefix h (v - 2 ^ h) hv'
          let U := UL ∪ UR.image sh
          refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_union.mp hp with hL | hR
            · obtain ⟨hp1, hp2⟩ := hUL1 p hL
              exact ⟨by omega, lt_of_lt_of_le hp2 (Nat.pow_le_pow_right (by omega) (by omega))⟩
            · rcases Finset.mem_image.mp hR with ⟨q, hq, rfl⟩
              obtain ⟨hq1, hq2⟩ := hUR1 q hq
              dsimp only [sh]
              refine ⟨by omega, ?_⟩
              have hsub : h + 1 - q.1 = (h - q.1) + 1 := by omega
              rw [hsub, pow_succ']; omega
          · intro p hp
            rcases Finset.mem_union.mp hp with hL | hR
            · intro x hx
              have hx' := Finset.mem_Ico.mp (hUL2 p hL hx)
              simp only [Finset.mem_Ico]; omega
            · rcases Finset.mem_image.mp hR with ⟨q, hq, rfl⟩
              intro x hx; dsimp only [sh] at hx
              rw [blockIco_shift h q.1 q.2 (hUR1 q hq).1] at hx
              rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
              have hy' := Finset.mem_Ico.mp (hUR2 q hq hy)
              simp only [Function.Embedding.coeFn_mk, Finset.mem_Ico]; omega
          · intro p hp q hq hpq
            rcases Finset.mem_union.mp hp with hLp | hRp <;> rcases Finset.mem_union.mp hq with hLq | hRq
            · exact hUL3 p hLp q hLq hpq
            · rcases Finset.mem_image.mp hRq with ⟨q0, hq0, rfl⟩
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have hx1' := Finset.mem_Ico.mp (hUL2 p hLp hx1)
              dsimp only [sh] at hx2
              rw [blockIco_shift h q0.1 q0.2 (hUR1 q0 hq0).1] at hx2
              rcases Finset.mem_map.mp hx2 with ⟨y, _, rfl⟩
              simp only [Function.Embedding.coeFn_mk] at hx1'; omega
            · rcases Finset.mem_image.mp hRp with ⟨p0, hp0, rfl⟩
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have hx2' := Finset.mem_Ico.mp (hUL2 q hLq hx2)
              dsimp only [sh] at hx1
              rw [blockIco_shift h p0.1 p0.2 (hUR1 p0 hp0).1] at hx1
              rcases Finset.mem_map.mp hx1 with ⟨y, _, rfl⟩
              simp only [Function.Embedding.coeFn_mk] at hx2'; omega
            · rcases Finset.mem_image.mp hRp with ⟨p0, hp0, rfl⟩
              rcases Finset.mem_image.mp hRq with ⟨q0, hq0, rfl⟩
              have hne0 : p0 ≠ q0 := fun heq => hpq (by rw [heq])
              rw [Finset.disjoint_left]; intro x hx1 hx2
              dsimp only [sh] at hx1 hx2
              rw [blockIco_shift h p0.1 p0.2 (hUR1 p0 hp0).1] at hx1
              rw [blockIco_shift h q0.1 q0.2 (hUR1 q0 hq0).1] at hx2
              rcases Finset.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩
              rcases Finset.mem_map.mp hx2 with ⟨y2, hy2, heqy⟩
              have hy12 : y1 = y2 := by simp at heqy; omega
              subst hy12
              exact Finset.disjoint_left.mp (hUR3 p0 hp0 q0 hq0 hne0) hy1 hy2
          · ext x
            simp only [U, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
            constructor
            · rintro ⟨p, hL | ⟨q, hq, rfl⟩, hx⟩
              · have hx' := Finset.mem_Ico.mp (hUL2 p hL hx); omega
              · dsimp only [sh] at hx
                rw [blockIco_shift h q.1 q.2 (hUR1 q hq).1] at hx
                rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
                have hy' := Finset.mem_Ico.mp (hUR2 q hq hy); simp; omega
            · intro ⟨hx1, hx2⟩
              by_cases hxh : x < 2 ^ h
              · have hmem : x ∈ Finset.Ico u (2 ^ h) := Finset.mem_Ico.mpr ⟨hx1, hxh⟩
                rw [← hUL4] at hmem
                rcases Finset.mem_biUnion.mp hmem with ⟨q, hq, hxq⟩
                exact ⟨q, Or.inl hq, hxq⟩
              · have hmem : x - 2 ^ h ∈ Finset.Ico 0 (v - 2 ^ h) := by
                  simp only [Finset.mem_Ico]; omega
                rw [← hUR4] at hmem
                rcases Finset.mem_biUnion.mp hmem with ⟨q, hq, hxq⟩
                refine ⟨sh q, Or.inr ⟨q, hq, rfl⟩, ?_⟩
                dsimp only [sh]
                rw [blockIco_shift h q.1 q.2 (hUR1 q hq).1, Finset.mem_map]
                exact ⟨x - 2 ^ h, hxq, by simp; omega⟩
          · intro ℓ hℓ
            rw [Finset.filter_union]
            calc ((UL.filter (fun p => p.1 = ℓ)) ∪ ((UR.image sh).filter (fun p => p.1 = ℓ))).card
                ≤ (UL.filter (fun p => p.1 = ℓ)).card + ((UR.image sh).filter (fun p => p.1 = ℓ)).card :=
                  Finset.card_union_le _ _
              _ ≤ 1 + 1 := by
                  by_cases hℓh : ℓ < h
                  · have hfilt : (UR.image sh).filter (fun p => p.1 = ℓ) =
                        (UR.filter (fun q => q.1 = ℓ)).image sh := by
                      ext p; simp only [Finset.mem_filter, Finset.mem_image]
                      constructor
                      · rintro ⟨⟨q, hq, rfl⟩, hp1⟩; exact ⟨q, ⟨hq, hp1⟩, rfl⟩
                      · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hq1⟩
                    rw [hfilt, Finset.card_image_of_injective _ hsh_inj]
                    exact add_le_add (hUL5 ℓ hℓh) (hUR5 ℓ hℓh)
                  · have h1 : UL.filter (fun p => p.1 = ℓ) = ∅ := by
                      rw [Finset.filter_eq_empty_iff]; intro p hp; have := (hUL1 p hp).1; omega
                    have h2 : (UR.image sh).filter (fun p => p.1 = ℓ) = ∅ := by
                      rw [Finset.filter_eq_empty_iff]; intro p hp
                      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
                      have := (hUR1 q hq).1; dsimp only [sh]; omega
                    simp [h1, h2]

/-- Finite Minkowski inequality in `ℓ²`:
`√(∑ i ∈ s, (∑ j ∈ t, c i j) ^ 2) ≤ ∑ j ∈ t, √(∑ i ∈ s, (c i j) ^ 2)` for `c ≥ 0`. -/
private lemma sqrt_sum_sq_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℝ)
    (hc : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ c i j) :
    Real.sqrt (∑ i ∈ s, (∑ j ∈ t, c i j) ^ 2) ≤ ∑ j ∈ t, Real.sqrt (∑ i ∈ s, (c i j) ^ 2) := by
  classical
  have htwo : ∀ (a b : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, 0 ≤ b i) →
      Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
        Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
    intro a b _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
    have hcs_sqrt : ∑ i ∈ s, a i * b i ≤
        Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
      exact (le_abs_self _).trans h1
    have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
        (∑ i ∈ s, (a i) ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, (b i) ^ 2) := by
      have h1 : ∀ i, (a i + b i) ^ 2 = (a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2 := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq_rhs : (Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2 =
        (∑ i ∈ s, (a i) ^ 2) +
          2 * (Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2)) +
          (∑ i ∈ s, (b i) ^ 2) := by
      rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      ring
    calc Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := htwo (fun i => c i a) (fun i => ∑ j ∈ t, c i j)
      (fun i hi => hc i hi a (Finset.mem_insert_self a t))
      (fun i hi => Finset.sum_nonneg fun j hj => hc i hi j (Finset.mem_insert_of_mem hj))
    exact h1.trans (by gcongr; exact ih fun i hi j hj => hc i hi j (Finset.mem_insert_of_mem hj))

/-- Dyadic-block quadratic variation bound for partial sums on `[0, 2^h)`. -/
private lemma partial_sum_chain_sq_le_dyadic {h l : ℕ} (w : ℕ → ℂ)
    (u : Fin (l + 1) → ℕ) (hmono : StrictMono u) (hlt : ∀ i, u i < 2 ^ h) :
    ∑ i : Fin l, ‖∑ n ∈ Finset.Ico (u i.castSucc) (u i.succ), w n‖ ^ 2 ≤
      2 * (∑ ℓ ∈ Finset.range h,
        Real.sqrt (∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2)) ^ 2 := by
  classical
  have hdec : ∀ i : Fin l,
      ∃ U : Finset (ℕ × ℕ),
        (∀ p ∈ U, p.1 < h ∧ p.2 < 2 ^ (h - p.1)) ∧
        (∀ p ∈ U, blockIco p.1 p.2 ⊆ Finset.Ico (u i.castSucc) (u i.succ)) ∧
        (∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint (blockIco p.1 p.2) (blockIco q.1 q.2)) ∧
        U.biUnion (fun p => blockIco p.1 p.2) = Finset.Ico (u i.castSucc) (u i.succ) ∧
        (∀ ℓ < h, (U.filter (fun p => p.1 = ℓ)).card ≤ 2) := fun i =>
    exists_dyadic_decomp h (u i.castSucc) (u i.succ) (le_of_lt (hmono Fin.castSucc_lt_succ)) (hlt i.succ)
  choose U hU1 hU2 hU3 hU4 hU5 using hdec
  -- Disjointness across distinct intervals `i ≠ j`
  have hU_disj : ∀ i j : Fin l, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro p hpi hpj
    obtain ⟨x, hx⟩ := blockIco_nonempty p.1 p.2
    have hxi := Finset.mem_Ico.mp (hU2 i p hpi hx)
    have hxj := Finset.mem_Ico.mp (hU2 j p hpj hx)
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij)
    rcases hlt_or with hltij | hltji
    · have hle : u i.succ ≤ u j.castSucc :=
        hmono.monotone (by change i.1 + 1 ≤ j.1; omega)
      omega
    · have hle : u j.succ ≤ u i.castSucc :=
        hmono.monotone (by change j.1 + 1 ≤ i.1; omega)
      omega
  let c (i : Fin l) (ℓ : ℕ) : ℝ :=
    ∑ p ∈ (U i).filter (fun p => p.1 = ℓ), ‖∑ n ∈ blockIco p.1 p.2, w n‖
  have hnorm_le : ∀ i : Fin l,
      ‖∑ n ∈ Finset.Ico (u i.castSucc) (u i.succ), w n‖ ≤ ∑ ℓ ∈ Finset.range h, c i ℓ := by
    intro i
    rw [← hU4 i, Finset.sum_biUnion (fun p hp q hq hpq => hU3 i p hp q hq hpq)]
    calc ‖∑ p ∈ U i, ∑ n ∈ blockIco p.1 p.2, w n‖
        ≤ ∑ p ∈ U i, ‖∑ n ∈ blockIco p.1 p.2, w n‖ := norm_sum_le _ _
      _ = ∑ ℓ ∈ Finset.range h, c i ℓ := by
          dsimp only [c]
          exact (Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.range h)
            (fun p hp => Finset.mem_range.mpr (hU1 i p hp).1) _).symm
  have hsum_c : ∑ i : Fin l, ‖∑ n ∈ Finset.Ico (u i.castSucc) (u i.succ), w n‖ ^ 2 ≤
      (∑ ℓ ∈ Finset.range h, Real.sqrt (∑ i : Fin l, (c i ℓ) ^ 2)) ^ 2 := by
    have h1 : ∑ i : Fin l, ‖∑ n ∈ Finset.Ico (u i.castSucc) (u i.succ), w n‖ ^ 2 ≤
        ∑ i : Fin l, (∑ ℓ ∈ Finset.range h, c i ℓ) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm_le i) 2
    have hmink := sqrt_sum_sq_sum_le Finset.univ (Finset.range h) c
      (fun i _ ℓ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmink 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact h1.trans hsq
  have hlevel : ∀ ℓ ∈ Finset.range h,
      Real.sqrt (∑ i : Fin l, (c i ℓ) ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2) := by
    intro ℓ hℓ
    have hℓlt : ℓ < h := Finset.mem_range.mp hℓ
    have hsq_le : ∑ i : Fin l, (c i ℓ) ^ 2 ≤
        2 * ∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2 := by
      have hi_le : ∀ i : Fin l,
          (c i ℓ) ^ 2 ≤ 2 * ∑ p ∈ (U i).filter (fun p => p.1 = ℓ), ‖∑ n ∈ blockIco p.1 p.2, w n‖ ^ 2 := by
        intro i
        dsimp only [c]
        have hcs : (∑ p ∈ (U i).filter (fun p => p.1 = ℓ), ‖∑ n ∈ blockIco p.1 p.2, w n‖) ^ 2 ≤
            (((U i).filter (fun p => p.1 = ℓ)).card : ℝ) *
              ∑ p ∈ (U i).filter (fun p => p.1 = ℓ), ‖∑ n ∈ blockIco p.1 p.2, w n‖ ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq ((U i).filter (fun p => p.1 = ℓ))
            (fun _ => (1 : ℝ)) (fun p => ‖∑ n ∈ blockIco p.1 p.2, w n‖)
          simpa [Finset.sum_const] using h
        have hcard : (((U i).filter (fun p => p.1 = ℓ)).card : ℝ) ≤ 2 := by
          exact_mod_cast hU5 i ℓ hℓlt
        exact hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      calc ∑ i : Fin l, (c i ℓ) ^ 2
          ≤ ∑ i : Fin l, 2 * ∑ p ∈ (U i).filter (fun p => p.1 = ℓ), ‖∑ n ∈ blockIco p.1 p.2, w n‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hi_le i
        _ = 2 * ∑ i : Fin l, ∑ p ∈ (U i).filter (fun p => p.1 = ℓ), ‖∑ n ∈ blockIco p.1 p.2, w n‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpw : Pairwise (fun i j : Fin l =>
                Disjoint ((U i).filter (fun p => p.1 = ℓ)) ((U j).filter (fun p => p.1 = ℓ))) :=
              fun i j hij => (hU_disj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            rw [← Finset.sum_biUnion (fun i _ j _ hij => hpw hij)]
            have hsub : Finset.univ.biUnion (fun i : Fin l => (U i).filter (fun p => p.1 = ℓ)) ⊆
                (Finset.range (2 ^ (h - ℓ))).image (fun b => (ℓ, b)) := by
              intro p hp
              rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
              rcases Finset.mem_filter.mp hpi with ⟨hpiU, hp1⟩
              refine Finset.mem_image.mpr ⟨p.2, ?_, Prod.ext hp1.symm rfl⟩
              rw [Finset.mem_range, ← hp1]; exact (hU1 i p hpiU).2
            calc ∑ p ∈ Finset.univ.biUnion (fun i : Fin l => (U i).filter (fun p => p.1 = ℓ)),
                    ‖∑ n ∈ blockIco p.1 p.2, w n‖ ^ 2
                ≤ ∑ p ∈ (Finset.range (2 ^ (h - ℓ))).image (fun b => (ℓ, b)),
                    ‖∑ n ∈ blockIco p.1 p.2, w n‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
              _ = ∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2 := by
                  rw [Finset.sum_image (fun b1 _ b2 _ h => congrArg Prod.snd h)]
    calc Real.sqrt (∑ i : Fin l, (c i ℓ) ^ 2)
        ≤ Real.sqrt (2 * ∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt 2 * Real.sqrt (∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
  calc ∑ i : Fin l, ‖∑ n ∈ Finset.Ico (u i.castSucc) (u i.succ), w n‖ ^ 2
      ≤ (∑ ℓ ∈ Finset.range h, Real.sqrt (∑ i : Fin l, (c i ℓ) ^ 2)) ^ 2 := hsum_c
    _ ≤ (∑ ℓ ∈ Finset.range h,
          Real.sqrt 2 * Real.sqrt (∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          (Finset.sum_le_sum hlevel) 2
    _ = 2 * (∑ ℓ ∈ Finset.range h,
          Real.sqrt (∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, w n‖ ^ 2)) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (by positivity)]

/-- Geometric series bound `∑_{d=0}^{n-1} (1 / √2)^d ≤ 4`. -/
private lemma geom_sum_inv_sqrt_two_le (n : ℕ) :
    ∑ d ∈ Finset.range n, ((1 / Real.sqrt 2) ^ d) ≤ 4 := by
  have hsq2 : 1 < Real.sqrt 2 := by
    have : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    simpa using this
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hr_lt : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one (by positivity)]; exact hsq2
  have h1sub_pos : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr hr_lt
  have h4 : 1 ≤ 4 * (1 - 1 / Real.sqrt 2) := by
    have hinv : 1 / Real.sqrt 2 < 3 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (4 : ℝ) < 3 * Real.sqrt 2 := by
        have h16 : (16 : ℝ) < 18 := by norm_num
        have hsq : Real.sqrt 16 < Real.sqrt 18 := Real.sqrt_lt_sqrt (by positivity) h16
        have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
          rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
        have h16' : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
        linarith
      linarith
    linarith
  have hgeom : (1 - 1 / Real.sqrt 2) * ∑ d ∈ Finset.range n, ((1 / Real.sqrt 2) ^ d) =
      1 - (1 / Real.sqrt 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hle : (1 - 1 / Real.sqrt 2) * ∑ d ∈ Finset.range n, ((1 / Real.sqrt 2) ^ d) ≤
      (1 - 1 / Real.sqrt 2) * 4 := by
    rw [hgeom]
    have hnn : 0 ≤ (1 / Real.sqrt 2) ^ n := by positivity
    linarith
  exact le_of_mul_le_mul_left hle h1sub_pos

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_of_nonneg hx n]

/-- Pointwise single-band variation bound for averages `A N = N⁻¹ ∑_{n=1}^N g n` on `[2^h, 2^(h+1))`. -/
private lemma avg_single_band_var_bound (g : ℕ → ℂ) (h : ℕ) :
    let H : ℕ := 2 ^ h
    let A : ℕ → ℂ := fun N => if N = 0 then 0 else ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g n
    let Vh : ℝ := 2 * (∑ ℓ ∈ Finset.range h,
      Real.sqrt (((H : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
        ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n)‖ ^ 2)) ^ 2
    (∀ (l : ℕ) (c : IncChain (Set.Ico H (2 * H)) l),
      ∑ i : Fin l, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤ 3 * ‖A H‖ ^ 2 + 6 * Vh) ∧
    (∀ N ∈ Set.Ico H (2 * H), ‖A N - A H‖ ^ 2 ≤ 3 * ‖A H‖ ^ 2 + 6 * Vh) := by
  intro H A Vh
  have hH_pos : 0 < H := Nat.pos_of_ne_zero (by positivity)
  have hH_rpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  let S : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, g n
  have hS_diff : ∀ a b : ℕ, H ≤ a → a ≤ b →
      S b - S a = ∑ n ∈ Finset.Ico (a - H) (b - H), g (H + 1 + n) := by
    intro a b ha hab
    have hsub : Finset.Icc 1 a ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right hab
    have hdiff : S b - S a = ∑ n ∈ Finset.Icc 1 b \ Finset.Icc 1 a, g n := by
      dsimp only [S]; rw [← Finset.sum_sdiff hsub]; ring
    rw [hdiff]
    refine Finset.sum_nbij (fun n => n - (H + 1)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hn
      simp only [Finset.mem_Ico]; omega
    · intro n1 hn1 n2 hn2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hn1 hn2
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      refine ⟨H + 1 + m, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le]; omega
    · intro n hn
      simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hn
      congr 1; omega
  have hVh_eq : Vh = ((H : ℝ) ^ 2)⁻¹ * (2 * (∑ ℓ ∈ Finset.range h,
      Real.sqrt (∑ b ∈ Finset.range (2 ^ (h - ℓ)),
        ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n)‖ ^ 2)) ^ 2) := by
    dsimp only [Vh]
    have hpull : ∀ ℓ, Real.sqrt (((H : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
          ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n)‖ ^ 2) =
        ((H : ℝ)⁻¹) * Real.sqrt (∑ b ∈ Finset.range (2 ^ (h - ℓ)),
          ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n)‖ ^ 2) := by
      intro ℓ
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hH_rpos.le]
    simp_rw [hpull, ← Finset.mul_sum, mul_pow, inv_pow]
    ring
  have hS_sup : ∀ N ∈ Set.Ico H (2 * H), ((H : ℝ) ^ 2)⁻¹ * ‖S N - S H‖ ^ 2 ≤ Vh := by
    intro N hN
    rcases eq_or_lt_of_le hN.1 with rfl | hlt
    · simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      dsimp only [Vh]; positivity
    · let u : Fin 2 → ℕ := ![0, N - H]
      have hmono : StrictMono u := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [u]
      have hlt2 : ∀ i, u i < 2 ^ h := by
        intro i; fin_cases i
        · simp [u, hH_pos]
        · simp [u]; have := hN.2; omega
      have hb := partial_sum_chain_sq_le_dyadic (fun n => g (H + 1 + n)) u hmono hlt2
      simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, u,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hb
      rw [hS_diff H N le_rfl hN.1, Nat.sub_self, hVh_eq]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hchain : ∀ (l : ℕ) (c : IncChain (Set.Ico H (2 * H)) l),
      ∑ i : Fin l, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤ 3 * ‖A H‖ ^ 2 + 6 * Vh := by
    intro l c
    -- Bound each step `A(N2) - A(N1)` into 3 terms
    have hstep : ∀ i : Fin l,
        ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤
          3 * (((H : ℝ) ^ 2)⁻¹ * ‖S (c.idx i.succ) - S (c.idx i.castSucc)‖ ^ 2) +
          3 * ((((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2 * ‖A H‖ ^ 2) +
          3 * ((((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2 * Vh) := by
      intro i
      set N1 := c.idx i.castSucc
      set N2 := c.idx i.succ
      have hN1 := c.mem i.castSucc
      have hN2 := c.mem i.succ
      have hN1_lt : N1 < N2 := c.strictMono Fin.castSucc_lt_succ
      have hN1_ne : N1 ≠ 0 := by have := hN1.1; omega
      have hN2_ne : N2 ≠ 0 := by have := hN2.1; omega
      have hH_ne : H ≠ 0 := hH_pos.ne'
      have hN1_rpos : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN1_ne)
      have hN2_rpos : (0 : ℝ) < (N2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN2_ne)
      have hHN1 : (H : ℝ) ≤ (N1 : ℝ) := Nat.cast_le.mpr hN1.1
      have hHN2 : (H : ℝ) ≤ (N2 : ℝ) := Nat.cast_le.mpr hN2.1
      have hsplit : A N2 - A N1 =
          ((N2 : ℂ)⁻¹) * (S N2 - S N1) +
          (((N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹) * ((H : ℂ) * A H)) +
          (((N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹) * (S N1 - S H)) := by
        have hAH : (H : ℂ) * A H = S H := by
          dsimp only [A, S]; simp only [hH_ne, ↓reduceIte]
          rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hH_ne)]
        dsimp only [A, S] at hAH ⊢
        simp only [hN1_ne, hN2_ne, ↓reduceIte, hAH]
        ring
      have h3sq : ∀ x y z : ℂ, ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
        intro x y z
        have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
          calc ‖x + y + z‖ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
            _ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by gcongr; exact norm_add_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]
      rw [hsplit]
      have ht1 : ‖((N2 : ℂ)⁻¹) * (S N2 - S N1)‖ ^ 2 ≤ ((H : ℝ) ^ 2)⁻¹ * ‖S N2 - S N1‖ ^ 2 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hH_rpos.le hHN2 2)) (sq_nonneg _)
      have hdiff_nn : 0 ≤ (N2 : ℝ) - (N1 : ℝ) := by
        have : (N1 : ℝ) ≤ (N2 : ℝ) := Nat.cast_le.mpr (le_of_lt hN1_lt); linarith
      have hinv_diff : ‖(N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹‖ = ((N2 : ℝ) - (N1 : ℝ)) / ((N1 : ℝ) * (N2 : ℝ)) := by
        have hceq : (N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹ = (((((N1 : ℝ) - (N2 : ℝ)) / ((N1 : ℝ) * (N2 : ℝ)) : ℝ) : ℂ)) := by
          push_cast; field_simp
        rw [hceq, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos hN1_rpos hN2_rpos), abs_of_neg (by
            have : (N1 : ℝ) < (N2 : ℝ) := Nat.cast_lt.mpr hN1_lt; linarith)]
        ring
      have hratio_le : ((N2 : ℝ) - (N1 : ℝ)) / ((N1 : ℝ) * (N2 : ℝ)) * (H : ℝ) ≤
          ((N2 : ℝ) - (N1 : ℝ)) / (H : ℝ) := by
        have hHH : (H : ℝ) ^ 2 ≤ (N1 : ℝ) * (N2 : ℝ) := by nlinarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hN1_rpos hN2_rpos) hH_rpos]
        nlinarith
      have hratio_nn : 0 ≤ ((N2 : ℝ) - (N1 : ℝ)) / ((N1 : ℝ) * (N2 : ℝ)) * (H : ℝ) :=
        mul_nonneg (div_nonneg hdiff_nn (mul_pos hN1_rpos hN2_rpos).le) hH_rpos.le
      have ht2 : ‖((N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹) * ((H : ℂ) * A H)‖ ^ 2 ≤
          (((N2 : ℝ) - (N1 : ℝ)) / (H : ℝ)) ^ 2 * ‖A H‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, hinv_diff, ← mul_assoc, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hratio_nn hratio_le 2) (sq_nonneg _)
      have ht3 : ‖((N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹) * (S N1 - S H)‖ ^ 2 ≤
          (((N2 : ℝ) - (N1 : ℝ)) / (H : ℝ)) ^ 2 * Vh := by
        rw [norm_mul, hinv_diff, mul_pow]
        have hrew : (((N2 : ℝ) - (N1 : ℝ)) / ((N1 : ℝ) * (N2 : ℝ))) ^ 2 * ‖S N1 - S H‖ ^ 2 =
            (((N2 : ℝ) - (N1 : ℝ)) / ((N1 : ℝ) * (N2 : ℝ)) * (H : ℝ)) ^ 2 *
              (((H : ℝ) ^ 2)⁻¹ * ‖S N1 - S H‖ ^ 2) := by
          field_simp
        rw [hrew]
        exact mul_le_mul (pow_le_pow_left₀ hratio_nn hratio_le 2)
          (hS_sup N1 hN1) (by positivity) (sq_nonneg _)
      have hb3 := h3sq (((N2 : ℂ)⁻¹) * (S N2 - S N1))
        (((N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹) * ((H : ℂ) * A H))
        (((N2 : ℂ)⁻¹ - (N1 : ℂ)⁻¹) * (S N1 - S H))
      linarith
    -- Sum `hstep` over `i : Fin l`
    have hsum_diffs : ∑ i : Fin l, (((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2 ≤ 1 := by
      have h1 : ∑ i : Fin l, (((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2 ≤
          (∑ i : Fin l, ((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2 := by
        have hnn : ∀ i : Fin l, 0 ≤ ((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ) := by
          intro i; apply div_nonneg _ hH_rpos.le
          have : (c.idx i.castSucc : ℝ) ≤ (c.idx i.succ : ℝ) :=
            Nat.cast_le.mpr (le_of_lt (c.strictMono Fin.castSucc_lt_succ))
          linarith
        have hgen : ∀ (t : Finset (Fin l)) (a : Fin l → ℝ), (∀ i ∈ t, 0 ≤ a i) →
            ∑ i ∈ t, (a i) ^ 2 ≤ (∑ i ∈ t, a i) ^ 2 := by
          intro t a ha; classical
          induction t using Finset.induction with
          | empty => simp
          | @insert x t hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
            have hax := ha x (Finset.mem_insert_self x t)
            have hst : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)
            have hih := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
            nlinarith
        exact hgen Finset.univ
          (fun i : Fin l => ((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ))
          (fun i _ => hnn i)
      have htele : ∑ i : Fin l, ((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ) =
          ((c.idx (Fin.last l) : ℝ) - (c.idx 0 : ℝ)) / (H : ℝ) := by
        rw [← Finset.sum_div]
        congr 1
        have htel_gen : ∀ {n : ℕ} (a : Fin (n + 1) → ℝ),
            ∑ i : Fin n, (a i.succ - a i.castSucc) = a (Fin.last n) - a 0 := by
          intro n; induction n with
          | zero => intro a; simp
          | succ n ih =>
            intro a
            rw [Fin.sum_univ_castSucc]
            have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
            simp_rw [hcast]
            rw [ih (fun j => a j.castSucc), Fin.succ_last, Fin.castSucc_zero]
            ring
        exact htel_gen (fun j : Fin (l + 1) => (c.idx j : ℝ))
      have hle1 : ((c.idx (Fin.last l) : ℝ) - (c.idx 0 : ℝ)) / (H : ℝ) ≤ 1 := by
        rw [div_le_one hH_rpos]
        have h0 := (c.mem 0).1
        have hl := (c.mem (Fin.last l)).2
        have h0r : (H : ℝ) ≤ (c.idx 0 : ℝ) := Nat.cast_le.mpr h0
        have hlr : (c.idx (Fin.last l) : ℝ) < 2 * (H : ℝ) := by exact_mod_cast hl
        linarith
      have hnn1 : 0 ≤ ((c.idx (Fin.last l) : ℝ) - (c.idx 0 : ℝ)) / (H : ℝ) := by
        rw [← htele]
        refine Finset.sum_nonneg fun i _ => div_nonneg ?_ hH_rpos.le
        have : (c.idx i.castSucc : ℝ) ≤ (c.idx i.succ : ℝ) :=
          Nat.cast_le.mpr (le_of_lt (c.strictMono Fin.castSucc_lt_succ))
        linarith
      calc ∑ i : Fin l, (((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2
          ≤ (((c.idx (Fin.last l) : ℝ) - (c.idx 0 : ℝ)) / (H : ℝ)) ^ 2 := by rw [← htele]; exact h1
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ hnn1 hle1 2
        _ = 1 := one_pow 2
    have hsum_S : ∑ i : Fin l, ((H : ℝ) ^ 2)⁻¹ * ‖S (c.idx i.succ) - S (c.idx i.castSucc)‖ ^ 2 ≤ Vh := by
      rw [← Finset.mul_sum, hVh_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let u : Fin (l + 1) → ℕ := fun j => c.idx j - H
      have hmono : StrictMono u := by
        intro i j hij
        have h1 := (c.mem i).1
        have hlt := c.strictMono hij
        dsimp only [u]; omega
      have hlt2 : ∀ j, u j < 2 ^ h := fun j => by
        have := (c.mem j).2; dsimp only [u]; omega
      have hrew : ∀ i : Fin l, S (c.idx i.succ) - S (c.idx i.castSucc) =
          ∑ n ∈ Finset.Ico (u i.castSucc) (u i.succ), g (H + 1 + n) := fun i =>
        hS_diff _ _ (c.mem i.castSucc).1 (le_of_lt (c.strictMono Fin.castSucc_lt_succ))
      simp_rw [hrew]
      exact partial_sum_chain_sq_le_dyadic (fun n => g (H + 1 + n)) u hmono hlt2
    calc ∑ i : Fin l, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2
        ≤ ∑ i : Fin l, (3 * (((H : ℝ) ^ 2)⁻¹ * ‖S (c.idx i.succ) - S (c.idx i.castSucc)‖ ^ 2) +
            3 * ((((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2 * ‖A H‖ ^ 2) +
            3 * ((((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2 * Vh)) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = 3 * (∑ i : Fin l, ((H : ℝ) ^ 2)⁻¹ * ‖S (c.idx i.succ) - S (c.idx i.castSucc)‖ ^ 2) +
          3 * ((∑ i : Fin l, (((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2) * ‖A H‖ ^ 2) +
          3 * ((∑ i : Fin l, (((c.idx i.succ : ℝ) - (c.idx i.castSucc : ℝ)) / (H : ℝ)) ^ 2) * Vh) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 3 * Vh + 3 * (1 * ‖A H‖ ^ 2) + 3 * (1 * Vh) := by
          have hVh_nn : 0 ≤ Vh := by dsimp only [Vh]; positivity
          gcongr
      _ = 3 * ‖A H‖ ^ 2 + 6 * Vh := by ring
  refine ⟨hchain, ?_⟩
  intro N hN
  rcases eq_or_lt_of_le hN.1 with rfl | hlt
  · simp only [sub_self, norm_zero, zero_pow two_ne_zero]
    have hVh_nn : 0 ≤ Vh := by dsimp only [Vh]; positivity
    positivity
  · let c : IncChain (Set.Ico H (2 * H)) 1 :=
      { idx := ![H, N]
        mem := fun j => by
          fin_cases j
          · change H ∈ Set.Ico H (2 * H); exact ⟨le_rfl, by omega⟩
          · exact hN
        strictMono := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all }
    have hb := hchain 1 c
    simpa [c] using hb

/-- Pointwise bound on `quadVarStarSq` over `{N | 2^m ≤ N}` by a sum over dyadic bands `h ≥ m`. -/
private lemma quadVarStarSq_le_tsum_bands (g : ℕ → ℂ) (m : ℕ) :
    let A : ℕ → ℂ := fun N => if N = 0 then 0 else ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g n
    let Vh : ℕ → ℝ := fun h => 2 * (∑ ℓ ∈ Finset.range h,
      Real.sqrt ((((2 ^ h : ℕ) : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
        ‖∑ n ∈ blockIco ℓ b, g (2 ^ h + 1 + n)‖ ^ 2)) ^ 2
    quadVarStarSq A {N : ℕ | 2 ^ m ≤ N} ≤
      ∑' h : ℕ, if m ≤ h then ENNReal.ofReal (48 * ‖A (2 ^ h)‖ ^ 2 + 72 * Vh h) else 0 := by
  intro A Vh
  unfold quadVarStarSq
  refine iSup_le fun l => iSup_le fun c => ?_
  let band : Fin (l + 1) → ℕ := fun j => Nat.log 2 (c.idx j)
  have hband_ge : ∀ j, m ≤ band j := fun j => by
    dsimp only [band]
    exact Nat.le_log_of_pow_le (by omega) (c.mem j)
  have hband_mem : ∀ j, c.idx j ∈ Set.Ico (2 ^ band j) (2 * 2 ^ band j) := fun j => by
    have hpos : 0 < c.idx j := lt_of_lt_of_le Nat.one_le_two_pow (c.mem j)
    refine ⟨Nat.pow_log_le_self 2 hpos.ne', ?_⟩
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by omega) (c.idx j)
  have hband_mono : Monotone band := fun i j hij =>
    Nat.log_mono_right (c.strictMono.monotone hij)
  let Hmax : ℕ := band (Fin.last l) + 1
  have hband_lt : ∀ j, band j < Hmax := fun j =>
    Nat.lt_succ_of_le (hband_mono (Fin.le_last j))
  -- Single-band variation bound for each `h`
  have hVh_nn : ∀ h, 0 ≤ Vh h := fun h => by dsimp only [Vh]; positivity
  let B : ℕ → ℝ := fun h => 48 * ‖A (2 ^ h)‖ ^ 2 + 72 * Vh h
  have hB_nn : ∀ h, 0 ≤ B h := fun h => by dsimp only [B]; linarith [sq_nonneg ‖A (2 ^ h)‖, hVh_nn h]
  have hsingle_pt : ∀ j : Fin (l + 1),
      ‖A (c.idx j) - A (2 ^ band j)‖ ^ 2 ≤ 3 * ‖A (2 ^ band j)‖ ^ 2 + 6 * Vh (band j) := fun j =>
    (avg_single_band_var_bound g (band j)).2 (c.idx j) (hband_mem j)
  -- Bound the within-band steps for each `h ∈ Ico m Hmax`
  have hwithin : ∀ h : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin l => band i.castSucc = h ∧ band i.succ = h),
          ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤
        3 * ‖A (2 ^ h)‖ ^ 2 + 6 * Vh h := by
    intro h
    set S := Finset.univ.filter (fun i : Fin l => band i.castSucc = h ∧ band i.succ = h)
    by_cases hS : S.Nonempty
    · let lo : Fin l := S.min' hS
      let hi : Fin l := S.max' hS
      have hlo_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
      have hhi_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hlohi : lo.1 ≤ hi.1 := Finset.min'_le S hi (Finset.max'_mem S hS)
      let len : ℕ := hi.1 - lo.1 + 1
      have hhi_lt : hi.1 + 1 < l + 1 := Nat.succ_lt_succ hi.2
      let c_sub : IncChain (Set.Ico (2 ^ h) (2 * 2 ^ h)) len :=
        { idx := fun j => c.idx ⟨lo.1 + j.1, by omega⟩
          mem := fun j => by
            have hge_lo : band lo.castSucc ≤ band ⟨lo.1 + j.1, by omega⟩ :=
              hband_mono (by change lo.1 ≤ lo.1 + j.1; omega)
            have hle_hi : band ⟨lo.1 + j.1, by omega⟩ ≤ band hi.succ :=
              hband_mono (by change lo.1 + j.1 ≤ hi.1 + 1; omega)
            have hbh : band ⟨lo.1 + j.1, by omega⟩ = h := by
              rw [hlo_mem.2.1] at hge_lo; rw [hhi_mem.2.2] at hle_hi; omega
            simpa [hbh] using hband_mem ⟨lo.1 + j.1, by omega⟩
          strictMono := fun a b hab => c.strictMono (by
            change lo.1 + a.1 < lo.1 + b.1; exact Nat.add_lt_add_left hab _) }
      have hsub_sum : ∑ i ∈ S, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤
          ∑ j : Fin len, ‖A (c_sub.idx j.succ) - A (c_sub.idx j.castSucc)‖ ^ 2 := by
        let f_emb : Fin l → Fin len := fun i =>
          if hle : i.1 ≤ hi.1 then ⟨i.1 - lo.1, by omega⟩ else ⟨0, by omega⟩
        have hinj : Set.InjOn f_emb (S : Set (Fin l)) := by
          intro a ha b hb heq
          have ha_lo : lo.1 ≤ a.1 := Finset.min'_le S a ha
          have hb_lo : lo.1 ≤ b.1 := Finset.min'_le S b hb
          have ha_hi : a.1 ≤ hi.1 := Finset.le_max' S a ha
          have hb_hi : b.1 ≤ hi.1 := Finset.le_max' S b hb
          have hval : (f_emb a).1 = (f_emb b).1 := congrArg Fin.val heq
          simp only [f_emb, ha_hi, hb_hi, ↓reduceDIte] at hval
          exact Fin.ext (by omega)
        have hterm_eq : ∀ i ∈ S,
            ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 =
            ‖A (c_sub.idx (f_emb i).succ) - A (c_sub.idx (f_emb i).castSucc)‖ ^ 2 := by
          intro i hiS
          have hi_lo : lo.1 ≤ i.1 := Finset.min'_le S i hiS
          have hi_hi : i.1 ≤ hi.1 := Finset.le_max' S i hiS
          have h1 : c.idx i.succ = c_sub.idx (f_emb i).succ := by
            dsimp only [c_sub, f_emb]; simp only [hi_hi, ↓reduceDIte]
            congr 1; apply Fin.ext; simp; omega
          have h2 : c.idx i.castSucc = c_sub.idx (f_emb i).castSucc := by
            dsimp only [c_sub, f_emb]; simp only [hi_hi, ↓reduceDIte]
            congr 1; apply Fin.ext; simp; omega
          rw [h1, h2]
        calc ∑ i ∈ S, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2
            = ∑ i ∈ S, ‖A (c_sub.idx (f_emb i).succ) - A (c_sub.idx (f_emb i).castSucc)‖ ^ 2 :=
              Finset.sum_congr rfl hterm_eq
          _ = ∑ j ∈ S.image f_emb, ‖A (c_sub.idx j.succ) - A (c_sub.idx j.castSucc)‖ ^ 2 :=
              (Finset.sum_image (f := fun j : Fin len => ‖A (c_sub.idx j.succ) - A (c_sub.idx j.castSucc)‖ ^ 2)
                (fun a ha b hb h => hinj ha hb h)).symm
          _ ≤ ∑ j : Fin len, ‖A (c_sub.idx j.succ) - A (c_sub.idx j.castSucc)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      exact hsub_sum.trans ((avg_single_band_var_bound g h).1 len c_sub)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith [sq_nonneg ‖A (2 ^ h)‖, hVh_nn h]
  -- Now split `∑ i : Fin l` into same-band and cross-band steps
  let sameSet : Finset (Fin l) := Finset.univ.filter (fun i => band i.castSucc = band i.succ)
  let crossSet : Finset (Fin l) := Finset.univ.filter (fun i => band i.castSucc ≠ band i.succ)
  have hpart : ∑ i : Fin l, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 =
      (∑ i ∈ sameSet, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2) +
      (∑ i ∈ crossSet, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin l => band i.castSucc = band i.succ)]
  -- Same-band total ≤ ∑_{h ∈ Ico m Hmax} (3 ‖A (2^h)‖^2 + 6 Vh h)
  have hsame_le : ∑ i ∈ sameSet, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤
      ∑ h ∈ Finset.Ico m Hmax, (3 * ‖A (2 ^ h)‖ ^ 2 + 6 * Vh h) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin l => band i.castSucc)
      (t := Finset.Ico m Hmax) (fun i _ => Finset.mem_Ico.mpr ⟨hband_ge _, hband_lt _⟩)]
    refine Finset.sum_le_sum fun h _ => ?_
    have hfilt_eq : sameSet.filter (fun i => band i.castSucc = h) =
        Finset.univ.filter (fun i : Fin l => band i.castSucc = h ∧ band i.succ = h) := by
      ext i; simp only [sameSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
    rw [hfilt_eq]; exact hwithin h
  -- Cross-band total: each `h` has at most 1 leaving and at most 1 entering crossing!
  have hcross_le : ∑ i ∈ crossSet, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤
      ∑ h ∈ Finset.Ico m Hmax, (32 * ‖A (2 ^ h)‖ ^ 2 + 48 * Vh h) := by
    have h4sq : ∀ a b d e : ℂ,
        ‖a + b + d + e‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖d‖ ^ 2 + 4 * ‖e‖ ^ 2 := by
      intro a b d e
      have h1 : ‖a + b + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ :=
        calc ‖a + b + d + e‖ ≤ ‖a + b + d‖ + ‖e‖ := norm_add_le _ _
          _ ≤ ‖a + b‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖a‖ - ‖e‖),
        sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖b‖ - ‖e‖), sq_nonneg (‖d‖ - ‖e‖)]
    have hstep_cross : ∀ i ∈ crossSet,
        ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤
          (16 * ‖A (2 ^ band i.castSucc)‖ ^ 2 + 24 * Vh (band i.castSucc)) +
          (16 * ‖A (2 ^ band i.succ)‖ ^ 2 + 24 * Vh (band i.succ)) := by
      intro i _
      have hrew : A (c.idx i.succ) - A (c.idx i.castSucc) =
          (A (c.idx i.succ) - A (2 ^ band i.succ)) + A (2 ^ band i.succ) +
          (-A (2 ^ band i.castSucc)) + (-(A (c.idx i.castSucc) - A (2 ^ band i.castSucc))) := by
        ring
      rw [hrew]
      have h4 := h4sq (A (c.idx i.succ) - A (2 ^ band i.succ)) (A (2 ^ band i.succ))
        (-A (2 ^ band i.castSucc)) (-(A (c.idx i.castSucc) - A (2 ^ band i.castSucc)))
      rw [norm_neg, norm_neg] at h4
      have hs1 := hsingle_pt i.castSucc
      have hs2 := hsingle_pt i.succ
      linarith
    have hleave_inj : Set.InjOn (fun i : Fin l => band i.castSucc) (crossSet : Set (Fin l)) := by
      intro i hi j hj heq
      dsimp only at heq
      by_contra hne
      have hi' : band i.castSucc < band i.succ :=
        lt_of_le_of_ne (hband_mono (le_of_lt Fin.castSucc_lt_succ)) (Finset.mem_filter.mp hi).2
      have hj' : band j.castSucc < band j.succ :=
        lt_of_le_of_ne (hband_mono (le_of_lt Fin.castSucc_lt_succ)) (Finset.mem_filter.mp hj).2
      rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hle : band i.succ ≤ band j.castSucc := hband_mono (by change i.1 + 1 ≤ j.1; omega)
        omega
      · have hle : band j.succ ≤ band i.castSucc := hband_mono (by change j.1 + 1 ≤ i.1; omega)
        omega
    have henter_inj : Set.InjOn (fun i : Fin l => band i.succ) (crossSet : Set (Fin l)) := by
      intro i hi j hj heq
      dsimp only at heq
      by_contra hne
      have hi' : band i.castSucc < band i.succ :=
        lt_of_le_of_ne (hband_mono (le_of_lt Fin.castSucc_lt_succ)) (Finset.mem_filter.mp hi).2
      have hj' : band j.castSucc < band j.succ :=
        lt_of_le_of_ne (hband_mono (le_of_lt Fin.castSucc_lt_succ)) (Finset.mem_filter.mp hj).2
      rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hle : band i.succ ≤ band j.castSucc := hband_mono (by change i.1 + 1 ≤ j.1; omega)
        omega
      · have hle : band j.succ ≤ band i.castSucc := hband_mono (by change j.1 + 1 ≤ i.1; omega)
        omega
    let Q (h : ℕ) : ℝ := 16 * ‖A (2 ^ h)‖ ^ 2 + 24 * Vh h
    have hQ_nn : ∀ h, 0 ≤ Q h := fun h => by dsimp only [Q]; linarith [sq_nonneg ‖A (2 ^ h)‖, hVh_nn h]
    have hsum1 : ∑ i ∈ crossSet, Q (band i.castSucc) ≤ ∑ h ∈ Finset.Ico m Hmax, Q h := by
      rw [← Finset.sum_image (f := Q) (fun a ha b hb h => hleave_inj ha hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun h hh => by
          rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
          exact Finset.mem_Ico.mpr ⟨hband_ge _, hband_lt _⟩)
        (fun h _ _ => hQ_nn h)
    have hsum2 : ∑ i ∈ crossSet, Q (band i.succ) ≤ ∑ h ∈ Finset.Ico m Hmax, Q h := by
      rw [← Finset.sum_image (f := Q) (fun a ha b hb h => henter_inj ha hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun h hh => by
          rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
          exact Finset.mem_Ico.mpr ⟨hband_ge _, hband_lt _⟩)
        (fun h _ _ => hQ_nn h)
    calc ∑ i ∈ crossSet, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2
        ≤ ∑ i ∈ crossSet, (Q (band i.castSucc) + Q (band i.succ)) :=
          Finset.sum_le_sum hstep_cross
      _ = (∑ i ∈ crossSet, Q (band i.castSucc)) + (∑ i ∈ crossSet, Q (band i.succ)) :=
          Finset.sum_add_distrib
      _ ≤ (∑ h ∈ Finset.Ico m Hmax, Q h) + (∑ h ∈ Finset.Ico m Hmax, Q h) :=
          add_le_add hsum1 hsum2
      _ = ∑ h ∈ Finset.Ico m Hmax, (32 * ‖A (2 ^ h)‖ ^ 2 + 48 * Vh h) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ => by dsimp only [Q]; ring
  -- Initial term `‖A (c.idx 0)‖ ^ 2 ≤ ∑_{h ∈ Ico m Hmax} (8 ‖A (2^h)‖^2 + 12 Vh h)`
  have hinit_le : ‖A (c.idx 0)‖ ^ 2 ≤
      ∑ h ∈ Finset.Ico m Hmax, (8 * ‖A (2 ^ h)‖ ^ 2 + 12 * Vh h) := by
    have h0 : ‖A (c.idx 0)‖ ^ 2 ≤ 8 * ‖A (2 ^ band 0)‖ ^ 2 + 12 * Vh (band 0) := by
      have htri : ‖A (c.idx 0)‖ ^ 2 ≤ 2 * ‖A (2 ^ band 0)‖ ^ 2 + 2 * ‖A (c.idx 0) - A (2 ^ band 0)‖ ^ 2 := by
        have h1 : ‖A (c.idx 0)‖ ≤ ‖A (2 ^ band 0)‖ + ‖A (c.idx 0) - A (2 ^ band 0)‖ := by
          have := norm_add_le (A (2 ^ band 0)) (A (c.idx 0) - A (2 ^ band 0))
          simpa using this
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖A (2 ^ band 0)‖ - ‖A (c.idx 0) - A (2 ^ band 0)‖)]
      have hs0 := hsingle_pt 0
      linarith
    exact h0.trans (Finset.single_le_sum
      (f := fun h => 8 * ‖A (2 ^ h)‖ ^ 2 + 12 * Vh h)
      (fun h _ => by linarith [sq_nonneg ‖A (2 ^ h)‖, hVh_nn h])
      (Finset.mem_Ico.mpr ⟨hband_ge 0, hband_lt 0⟩))
  -- Combine all pieces into `∑_{h ∈ Ico m Hmax} B h`
  have htotal : ‖A (c.idx 0)‖ ^ 2 + ∑ i : Fin l, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2 ≤
      ∑ h ∈ Finset.Ico m Hmax, B h := by
    calc ‖A (c.idx 0)‖ ^ 2 + ∑ i : Fin l, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2
        = ‖A (c.idx 0)‖ ^ 2 +
            (∑ i ∈ sameSet, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2) +
            (∑ i ∈ crossSet, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2) := by
          rw [hpart]; ring
      _ ≤ (∑ h ∈ Finset.Ico m Hmax, (8 * ‖A (2 ^ h)‖ ^ 2 + 12 * Vh h)) +
            (∑ h ∈ Finset.Ico m Hmax, (3 * ‖A (2 ^ h)‖ ^ 2 + 6 * Vh h)) +
            (∑ h ∈ Finset.Ico m Hmax, (32 * ‖A (2 ^ h)‖ ^ 2 + 48 * Vh h)) := by
          linarith
      _ = ∑ h ∈ Finset.Ico m Hmax, (43 * ‖A (2 ^ h)‖ ^ 2 + 66 * Vh h) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ ∑ h ∈ Finset.Ico m Hmax, B h :=
          Finset.sum_le_sum fun h _ => by dsimp only [B]; linarith [sq_nonneg ‖A (2 ^ h)‖, hVh_nn h]
  calc ENNReal.ofReal (‖A (c.idx 0)‖ ^ 2 + ∑ i : Fin l, ‖A (c.idx i.succ) - A (c.idx i.castSucc)‖ ^ 2)
      ≤ ENNReal.ofReal (∑ h ∈ Finset.Ico m Hmax, B h) := ENNReal.ofReal_le_ofReal htotal
    _ = ∑ h ∈ Finset.Ico m Hmax, ENNReal.ofReal (B h) :=
        ENNReal.ofReal_sum_of_nonneg fun h _ => hB_nn h
    _ = ∑ h ∈ Finset.Ico m Hmax, (if m ≤ h then ENNReal.ofReal (B h) else 0) :=
        Finset.sum_congr rfl fun h hh => by simp [(Finset.mem_Ico.mp hh).1]
    _ ≤ ∑' h : ℕ, if m ≤ h then ENNReal.ofReal (B h) else 0 :=
        ENNReal.sum_le_tsum (Finset.Ico m Hmax)

/-- Measurable band-sum upper bound underlying both `BE:Theorem 6` and `thm:introbox`. -/
private theorem be_theorem_6_measurable_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : Fin k → X ≃ᵐ X) (_hT : CommutingAutomorphisms μ T)
        (f : Fin k → X → ℂ) (_hf_meas : ∀ i, Measurable (f i)) (_hf_bdd : ∀ i x, ‖f i x‖ ≤ 1),
        ∃ B : ℕ → X → ℝ,
          (∀ h, Measurable (B h)) ∧
          (∀ h x, 0 ≤ B h x) ∧
          (∀ m x, quadVarStarSq (fun N => multipleErgodicAvgAuto T f N x) {N : ℕ | 2 ^ m ≤ N} ≤
            ∑' h : ℕ, if m ≤ h then ENNReal.ofReal (B h x) else 0) ∧
          (∀ m, ∫⁻ x, (∑' h : ℕ, if m ≤ h then ENNReal.ofReal (B h x) else 0) ∂μ ≤
            ENNReal.ofReal C_k *
              ∑' j : ℕ, ENNReal.ofReal
                (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * twoBoxProd hk μ T f (2 ^ j))) := by
  obtain ⟨C0, hC0_pos, hinterv⟩ := interval_mean_l2_bound hk
  refine ⟨40000 * C0 ^ 2, by positivity, ?_⟩
  intro X _ μ _ T hT f hf_meas hf_bdd
  let g : ℕ → X → ℂ := fun n x => ∏ i : Fin k, f i ((T i)^[n] x)
  have hg_eq : ∀ n x, g n x = ∏ i : Fin k, f i (autoPow (T i) (n : ℤ) x) := fun n x => by
    dsimp only [g]; refine Finset.prod_congr rfl fun i _ => by rw [autoPow_ofNat]
  have hg_meas : ∀ n, Measurable (g n) := fun n => by
    have hfun : g n = fun x => ∏ i : Fin k, f i (autoPow (T i) (n : ℤ) x) := funext (hg_eq n)
    rw [hfun]
    exact Finset.measurable_prod _ fun i _ => (hf_meas i).comp (autoPow (T i) _).measurable
  have hg_bdd : ∀ n x, ‖g n x‖ ≤ 1 := fun n x => by
    dsimp only [g]; rw [norm_prod]
    exact prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) (fun i _ => hf_bdd i _)
  let Vh (h : ℕ) (x : X) : ℝ :=
    2 * (∑ ℓ ∈ Finset.range h,
      Real.sqrt ((((2 ^ h : ℕ) : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
        ‖∑ n ∈ blockIco ℓ b, g (2 ^ h + 1 + n) x‖ ^ 2)) ^ 2
  let B (h : ℕ) (x : X) : ℝ :=
    48 * ‖multipleErgodicAvgAuto T f (2 ^ h) x‖ ^ 2 + 72 * Vh h x
  have hA_meas : ∀ N, Measurable (fun x => multipleErgodicAvgAuto T f N x) := fun N => by
    by_cases hN : N = 0
    · subst hN; simp [multipleErgodicAvgAuto, multipleErgodicAvg]
    · have hEq : (fun x => multipleErgodicAvgAuto T f N x) =
          fun x => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g n x := by
        funext x; simp [multipleErgodicAvgAuto, multipleErgodicAvg, hN, g]
      rw [hEq]; exact measurable_const.mul (Finset.measurable_sum _ fun n _ => hg_meas n)
  have hVh_meas : ∀ h, Measurable (Vh h) := fun h =>
    measurable_const.mul ((Finset.measurable_sum _ fun ℓ _ =>
      Real.continuous_sqrt.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun b _ =>
          ((Finset.measurable_sum _ fun n _ => hg_meas _).norm.pow_const 2)))).pow_const 2)
  have hB_meas : ∀ h, Measurable (B h) := fun h =>
    (measurable_const.mul ((hA_meas (2 ^ h)).norm.pow_const 2)).add (measurable_const.mul (hVh_meas h))
  have hB_nn : ∀ h x, 0 ≤ B h x := fun h x => by
    dsimp only [B, Vh]; positivity
  have hpt : ∀ m x, quadVarStarSq (fun N => multipleErgodicAvgAuto T f N x) {N : ℕ | 2 ^ m ≤ N} ≤
      ∑' h : ℕ, if m ≤ h then ENNReal.ofReal (B h x) else 0 := fun m x =>
    quadVarStarSq_le_tsum_bands (fun n => g n x) m
  -- Real L2 triangle inequality for nonnegative bounded measurable functions
  have hl2_real_sum : ∀ {ι : Type} (t : Finset ι) (u : ι → X → ℝ),
      (∀ i ∈ t, Measurable (u i)) → (∀ i ∈ t, ∀ x, 0 ≤ u i x) → (∀ i ∈ t, ∃ M, ∀ x, u i x ≤ M) →
      Real.sqrt (∫ x, (∑ i ∈ t, u i x) ^ 2 ∂μ) ≤ ∑ i ∈ t, Real.sqrt (∫ x, (u i x) ^ 2 ∂μ) := by
    intro ι t u hmeas hnn hbdd
    classical
    have htwo : ∀ (a b : X → ℝ), Measurable a → Measurable b →
        (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) → (∃ M, ∀ x, a x ≤ M) → (∃ M, ∀ x, b x ≤ M) →
        Real.sqrt (∫ x, (a x + b x) ^ 2 ∂μ) ≤
          Real.sqrt (∫ x, (a x) ^ 2 ∂μ) + Real.sqrt (∫ x, (b x) ^ 2 ∂μ) := by
      intro a b ha hb ha0 hb0 ⟨Ma, hMa⟩ ⟨Mb, hMb⟩
      have ha2 : Integrable (fun x => (a x) ^ 2) μ :=
        Integrable.of_bound (ha.pow_const 2).aestronglyMeasurable (Ma ^ 2)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (ha0 x) (hMa x) 2)
      have hb2 : Integrable (fun x => (b x) ^ 2) μ :=
        Integrable.of_bound (hb.pow_const 2).aestronglyMeasurable (Mb ^ 2)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hb0 x) (hMb x) 2)
      have hab : Integrable (fun x => a x * b x) μ :=
        Integrable.of_bound (ha.mul hb).aestronglyMeasurable (Ma * Mb)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (ha0 x) (hb0 x))]
            exact mul_le_mul (hMa x) (hMb x) (hb0 x) ((ha0 x).trans (hMa x)))
      have hcs := integral_mul_le_sqrt_mul_sqrt a b ha2 hb2 hab
      have hexp : (fun x => (a x + b x) ^ 2) = fun x => (a x) ^ 2 + (2 * (a x * b x) + (b x) ^ 2) := by
        funext x; ring
      have ha1 := integral_add ha2 ((hab.const_mul 2).add hb2)
      have ha2' := integral_add (hab.const_mul 2) hb2
      dsimp only [Pi.add_apply] at ha1 ha2'
      rw [hexp, ha1, ha2', integral_const_mul]
      have hnn_a : 0 ≤ ∫ x, (a x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hnn_b : 0 ≤ ∫ x, (b x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hsq_rhs : (Real.sqrt (∫ x, (a x) ^ 2 ∂μ) + Real.sqrt (∫ x, (b x) ^ 2 ∂μ)) ^ 2 =
          (∫ x, (a x) ^ 2 ∂μ) + 2 * (Real.sqrt (∫ x, (a x) ^ 2 ∂μ) * Real.sqrt (∫ x, (b x) ^ 2 ∂μ)) +
            (∫ x, (b x) ^ 2 ∂μ) := by
        rw [add_sq, Real.sq_sqrt hnn_a, Real.sq_sqrt hnn_b]; ring
      calc Real.sqrt ((∫ x, (a x) ^ 2 ∂μ) + (2 * ∫ x, a x * b x ∂μ + ∫ x, (b x) ^ 2 ∂μ))
          ≤ Real.sqrt ((Real.sqrt (∫ x, (a x) ^ 2 ∂μ) + Real.sqrt (∫ x, (b x) ^ 2 ∂μ)) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (∫ x, (a x) ^ 2 ∂μ) + Real.sqrt (∫ x, (b x) ^ 2 ∂μ) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    induction t using Finset.induction with
    | empty =>
      have h0 : (fun x => ∑ i ∈ (∅ : Finset ι), u i x) = fun _ => 0 := by funext x; simp
      simp [h0]
    | @insert a t ha ih =>
      have hfun : ∀ x, ∑ i ∈ insert a t, u i x = u a x + ∑ i ∈ t, u i x := fun x =>
        Finset.sum_insert ha
      simp_rw [hfun]
      rw [Finset.sum_insert ha]
      have hm_rest : Measurable (fun x => ∑ i ∈ t, u i x) :=
        Finset.measurable_sum t fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
      have hnn_rest : ∀ x, 0 ≤ ∑ i ∈ t, u i x := fun x =>
        Finset.sum_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi) x
      have hbdd_rest : ∃ M, ∀ x, ∑ i ∈ t, u i x ≤ M := by
        choose M hM using fun i : {i // i ∈ t} => hbdd i.1 (Finset.mem_insert_of_mem i.2)
        refine ⟨∑ i ∈ t.attach, M i, fun x => ?_⟩
        rw [← Finset.sum_attach t (fun i => u i x)]
        exact Finset.sum_le_sum fun i _ => hM i x
      exact (htwo (u a) (fun x => ∑ i ∈ t, u i x) (hmeas a (Finset.mem_insert_self a t)) hm_rest
        (hnn a (Finset.mem_insert_self a t)) hnn_rest (hbdd a (Finset.mem_insert_self a t)) hbdd_rest).trans
        (add_le_add le_rfl (ih (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
          (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
          (fun i hi => hbdd i (Finset.mem_insert_of_mem hi))))
  -- Integrate `B h x` for a single dyadic band `h`
  let P (j : ℕ) : ℝ := twoBoxProd hk μ T f (2 ^ j)
  have hP_nn : ∀ j, 0 ≤ P j := fun j => by
    dsimp only [P, twoBoxProd]; positivity
  have hB_int : ∀ h : ℕ,
      ∫⁻ x, ENNReal.ofReal (B h x) ∂μ ≤
        ENNReal.ofReal (10000 * C0 ^ 2 *
          ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j) := by
    intro h
    set H := 2 ^ h
    have hH_pos : 0 < H := Nat.one_le_two_pow
    have hH_rpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
    have hH_cast : (H : ℝ) = (2 : ℝ) ^ h := by dsimp only [H]; push_cast; rfl
    -- Integrability of `B h` (uniformly bounded)
    have hA_bdd : ∀ x, ‖multipleErgodicAvgAuto T f H x‖ ≤ 1 := by
      intro x
      have hHne : H ≠ 0 := hH_pos.ne'
      dsimp only [multipleErgodicAvgAuto, multipleErgodicAvg]
      simp only [hHne, ↓reduceIte, norm_mul, norm_inv, Complex.norm_natCast]
      have hs : ‖∑ n ∈ Finset.Icc 1 H, ∏ i : Fin k, f i ((T i)^[n] x)‖ ≤ (H : ℝ) := by
        calc ‖∑ n ∈ Finset.Icc 1 H, ∏ i : Fin k, f i ((T i)^[n] x)‖
            ≤ ∑ n ∈ Finset.Icc 1 H, ‖g n x‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg_bdd n x
          _ = (H : ℝ) := by simp
      calc ((H : ℝ)⁻¹) * _ ≤ ((H : ℝ)⁻¹) * (H : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := inv_mul_cancel₀ hH_rpos.ne'
    let R (ℓ : ℕ) (x : X) : ℝ :=
      Real.sqrt (((H : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
        ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2)
    have hR_bdd : ∀ ℓ ∈ Finset.range h, ∀ x, R ℓ x ≤ 1 := by
      intro ℓ hℓ x
      have hℓlt : ℓ < h := Finset.mem_range.mp hℓ
      dsimp only [R]; rw [Real.sqrt_le_one]
      have hterm : ∀ b : ℕ, ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 ≤ ((2 ^ ℓ : ℕ) : ℝ) ^ 2 := by
        intro b
        have h1 : ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
          calc ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖
              ≤ ∑ n ∈ blockIco ℓ b, ‖g (H + 1 + n) x‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ blockIco ℓ b, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg_bdd _ x
            _ = ((2 ^ ℓ : ℕ) : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one, blockIco, Nat.card_Ico]
                have hsub : (b + 1) * 2 ^ ℓ - b * 2 ^ ℓ = 2 ^ ℓ := by
                  rw [add_mul, one_mul, Nat.add_sub_cancel_left]
                rw [hsub]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsum : ∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 ≤
          ((H : ℝ) ^ 2) := by
        calc ∑ b ∈ Finset.range (2 ^ (h - ℓ)), ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2
            ≤ ∑ _b ∈ Finset.range (2 ^ (h - ℓ)), ((2 ^ ℓ : ℕ) : ℝ) ^ 2 :=
              Finset.sum_le_sum fun b _ => hterm b
          _ = ((2 ^ (h - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ 2 := by simp
          _ ≤ ((2 ^ (h - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) * (((2 ^ (h - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ)) := by
              have h1 : (1 : ℝ) ≤ ((2 ^ (h - ℓ) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
              have h2 : 0 ≤ ((2 ^ (h - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
              have hle := mul_le_mul_of_nonneg_left h1 h2
              linarith
          _ = (H : ℝ) ^ 2 := by
              have hpow : ((2 ^ (h - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) = (H : ℝ) := by
                dsimp only [H]; push_cast; rw [← pow_add, Nat.sub_add_cancel (le_of_lt hℓlt)]
              rw [hpow, sq]
      calc ((H : ℝ) ^ 2)⁻¹ * _ ≤ ((H : ℝ) ^ 2)⁻¹ * (H : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hB_integrable : Integrable (B h) μ := by
      refine Integrable.of_bound (hB_meas h).aestronglyMeasurable (48 + 72 * 2 * (h : ℝ) ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (hB_nn h x)]
      have hA2 : ‖multipleErgodicAvgAuto T f H x‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (multipleErgodicAvgAuto T f H x), hA_bdd x]
      have hsumR : ∑ ℓ ∈ Finset.range h, R ℓ x ≤ (h : ℝ) := by
        calc ∑ ℓ ∈ Finset.range h, R ℓ x ≤ ∑ _ℓ ∈ Finset.range h, (1 : ℝ) :=
              Finset.sum_le_sum fun ℓ hℓ => hR_bdd ℓ hℓ x
          _ = (h : ℝ) := by simp
      have hVh_le : Vh h x ≤ 2 * (h : ℝ) ^ 2 := by
        change 2 * (∑ ℓ ∈ Finset.range h, R ℓ x) ^ 2 ≤ 2 * (h : ℝ) ^ 2
        have hnnR : 0 ≤ ∑ ℓ ∈ Finset.range h, R ℓ x :=
          Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        have hsq := pow_le_pow_left₀ hnnR hsumR 2
        linarith
      dsimp only [B]; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hB_integrable (Filter.Eventually.of_forall (hB_nn h))]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Bound `∫ B h = 48 ∫ ‖A H‖^2 + 72 ∫ Vh h`
    have hA2_int : Integrable (fun x => ‖multipleErgodicAvgAuto T f H x‖ ^ 2) μ :=
      Integrable.of_bound ((hA_meas H).norm.pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (multipleErgodicAvgAuto T f H x), hA_bdd x])
    have hVh_int : Integrable (Vh h) μ :=
      Integrable.of_bound (hVh_meas h).aestronglyMeasurable (2 * (h : ℝ) ^ 2)
        (Filter.Eventually.of_forall fun x => by
          have hnnR : 0 ≤ ∑ ℓ ∈ Finset.range h, R ℓ x :=
            Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
          have hsumR : ∑ ℓ ∈ Finset.range h, R ℓ x ≤ (h : ℝ) :=
            (Finset.sum_le_sum fun ℓ hℓ => hR_bdd ℓ hℓ x).trans (by simp)
          rw [Real.norm_of_nonneg (by dsimp only [Vh]; positivity)]
          change 2 * (∑ ℓ ∈ Finset.range h, R ℓ x) ^ 2 ≤ 2 * (h : ℝ) ^ 2
          nlinarith [pow_le_pow_left₀ hnnR hsumR 2])
    have hsplit_int : ∫ x, B h x ∂μ =
        48 * (∫ x, ‖multipleErgodicAvgAuto T f H x‖ ^ 2 ∂μ) + 72 * (∫ x, Vh h x ∂μ) := by
      have ha := integral_add (hA2_int.const_mul 48) (hVh_int.const_mul 72)
      change ∫ x, (48 * ‖multipleErgodicAvgAuto T f H x‖ ^ 2 + 72 * Vh h x) ∂μ = _
      rw [ha, integral_const_mul, integral_const_mul]
    rw [hsplit_int]
    -- Weighted Cauchy-Schwarz sum `S_h := ∑_{j=0}^h √(2^j / 2^h) √(P j)`
    let Sh : ℝ := ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * Real.sqrt (P j)
    have hSh_sq : Sh ^ 2 ≤ 4 * ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (h + 1))
        (fun j => Real.sqrt (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h)))
        (fun j => Real.sqrt (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h)) * Real.sqrt (P j))
      have hprod : ∀ j, Real.sqrt (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h)) *
          (Real.sqrt (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h)) * Real.sqrt (P j)) =
          Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * Real.sqrt (P j) := fun j => by
        rw [← mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      have hsq1 : ∀ j, (Real.sqrt (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h))) ^ 2 =
          Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) := fun j => Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsq2 : ∀ j, (Real.sqrt (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h)) * Real.sqrt (P j)) ^ 2 =
          Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j := fun j => by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hP_nn j)]
      simp_rw [hprod, hsq1, hsq2] at hcs
      have hw_sum : ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) ≤ 4 := by
        have hrew : ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) =
            ∑ d ∈ Finset.range (h + 1), (1 / Real.sqrt 2) ^ d := by
          refine Finset.sum_nbij (fun j => h - j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro j1 hj1 j2 hj2 heq; dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2; omega
          · intro d hd; simp only [Finset.mem_coe, Finset.mem_range] at hd
            exact ⟨h - d, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro j hj
            have hjh : j ≤ h := by rw [Finset.mem_range] at hj; omega
            have hdiv : (2 : ℝ) ^ j / (2 : ℝ) ^ h = (1 / (2 : ℝ)) ^ (h - j) := by
              rw [one_div, inv_pow, div_eq_mul_inv]
              have h2 : (2 : ℝ) ^ h = (2 : ℝ) ^ j * (2 : ℝ) ^ (h - j) := by
                rw [← pow_add, Nat.add_sub_cancel' hjh]
              rw [h2]; field_simp
            rw [hdiv, sqrt_pow_of_nonneg (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one]
        rw [hrew]; exact geom_sum_inv_sqrt_two_le (h + 1)
      exact hcs.trans (mul_le_mul_of_nonneg_right hw_sum
        (Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (hP_nn j)))
    -- Bound `∫ ‖A H‖^2 ≤ (C0 * Sh)^2`
    have hAH_bound : ∫ x, ‖multipleErgodicAvgAuto T f H x‖ ^ 2 ∂μ ≤ (C0 * Sh) ^ 2 := by
      have hA_eq : ∀ x, multipleErgodicAvgAuto T f H x =
          ((H : ℂ)⁻¹) * ∑ t ∈ Finset.range H,
            ∏ i : Fin k, f i (autoPow (T i) ((1 + t : ℕ) : ℤ) x) := by
        intro x
        have hHne : H ≠ 0 := hH_pos.ne'
        dsimp only [multipleErgodicAvgAuto, multipleErgodicAvg]
        simp only [hHne, ↓reduceIte]; congr 1
        refine Finset.sum_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
        · intro n1 hn1 n2 hn2 heq
          dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hn1 hn2; omega
        · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht
          exact ⟨1 + t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [autoPow_ofNat]; congr 2; omega
      simp_rw [hA_eq]
      have hint := hinterv μ T hT f hf_meas hf_bdd 1 h
      have hle_Sh : ∑ j ∈ Finset.range (h + 1), (((2 : ℝ) ^ j) / (H : ℝ)) * Real.sqrt (P j) ≤ Sh := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjh : j ≤ h := by rw [Finset.mem_range] at hj; omega
        rw [hH_cast]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hle1 : (2 : ℝ) ^ j / (2 : ℝ) ^ h ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) hjh
        have hsq : ((2 : ℝ) ^ j / (2 : ℝ) ^ h) ^ 2 ≤ (2 : ℝ) ^ j / (2 : ℝ) ^ h := by
          nlinarith [div_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 2) j)
            (pow_nonneg (by positivity : (0 : ℝ) ≤ 2) h)]
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hsqrt_le : Real.sqrt (∫ x, ‖((H : ℂ)⁻¹) * ∑ t ∈ Finset.range H,
            ∏ i : Fin k, f i (autoPow (T i) ((1 + t : ℕ) : ℤ) x)‖ ^ 2 ∂μ) ≤ C0 * Sh :=
        hint.trans (mul_le_mul_of_nonneg_left hle_Sh hC0_pos.le)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    -- Bound `∫ Vh h ≤ 2 * (4 * C0 * Sh)^2 = 32 * C0^2 * Sh^2`
    have hVh_bound : ∫ x, Vh h x ∂μ ≤ 32 * (C0 * Sh) ^ 2 := by
      have hVh_rew : (fun x => Vh h x) = fun x => 2 * (∑ ℓ ∈ Finset.range h, R ℓ x) ^ 2 := rfl
      rw [hVh_rew, integral_const_mul]
      have hR_meas : ∀ ℓ, Measurable (R ℓ) := fun ℓ =>
        Real.continuous_sqrt.measurable.comp (measurable_const.mul
          (Finset.measurable_sum _ fun b _ =>
            (Finset.measurable_sum _ fun n _ => hg_meas _).norm.pow_const 2))
      have hmink := hl2_real_sum (Finset.range h) R (fun ℓ _ => hR_meas ℓ)
        (fun ℓ _ x => Real.sqrt_nonneg _) (fun ℓ hℓ => ⟨1, hR_bdd ℓ hℓ⟩)
      -- Bound each `√(∫ R ℓ ^ 2)` using `interval_mean_l2_bound`
      have hR_l2 : ∀ ℓ ∈ Finset.range h,
          Real.sqrt (∫ x, (R ℓ x) ^ 2 ∂μ) ≤
            C0 * Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
              ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j) := by
        intro ℓ hℓ
        have hℓlt : ℓ < h := Finset.mem_range.mp hℓ
        have hR2 : ∀ x, (R ℓ x) ^ 2 = ((H : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
            ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 := fun x =>
          Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        simp_rw [hR2]
        have hint_b : ∀ b : ℕ, Integrable (fun x => ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2) μ := fun b =>
          Integrable.of_bound ((Finset.measurable_sum _ fun n _ => hg_meas _).norm.pow_const 2).aestronglyMeasurable
            (((2 ^ ℓ : ℕ) : ℝ) ^ 2)
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have h1 : ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
                calc ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖
                    ≤ ∑ n ∈ blockIco ℓ b, ‖g (H + 1 + n) x‖ := norm_sum_le _ _
                  _ ≤ ∑ _n ∈ blockIco ℓ b, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg_bdd _ x
                  _ = ((2 ^ ℓ : ℕ) : ℝ) := by
                      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, blockIco, Nat.card_Ico]
                      have hsub : (b + 1) * 2 ^ ℓ - b * 2 ^ ℓ = 2 ^ ℓ := by
                        rw [add_mul, one_mul, Nat.add_sub_cancel_left]
                      rw [hsub]
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
        rw [integral_const_mul, integral_finset_sum' _ (fun b _ => hint_b b)]
        have hblock_int : ∀ b : ℕ,
            ∫ x, ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 ∂μ ≤
              ((2 : ℝ) ^ ℓ) ^ 2 *
                (C0 * ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j)) ^ 2 := by
          intro b
          set s := H + 1 + b * 2 ^ ℓ
          have hblock_eq : ∀ x, ∑ n ∈ blockIco ℓ b, g (H + 1 + n) x =
              ((2 ^ ℓ : ℕ) : ℂ) * (((2 ^ ℓ : ℕ) : ℂ)⁻¹ *
                ∑ t ∈ Finset.range (2 ^ ℓ), ∏ i : Fin k, f i (autoPow (T i) ((s + t : ℕ) : ℤ) x)) := by
            intro x
            have hne : ((2 ^ ℓ : ℕ) : ℂ) ≠ 0 := by positivity
            rw [mul_inv_cancel_left₀ hne]
            refine Finset.sum_nbij (fun n => n - b * 2 ^ ℓ) ?_ ?_ ?_ ?_
            · intro n hn; simp only [blockIco, Finset.mem_Ico] at hn
              simp only [Finset.mem_range]
              have : (b + 1) * 2 ^ ℓ = b * 2 ^ ℓ + 2 ^ ℓ := by ring
              omega
            · intro n1 hn1 n2 hn2 heq
              dsimp only at heq; simp only [Finset.mem_coe, blockIco, Finset.mem_Ico] at hn1 hn2; omega
            · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht
              refine ⟨b * 2 ^ ℓ + t, ?_, by dsimp only; omega⟩
              simp only [Finset.mem_coe, blockIco, Finset.mem_Ico]
              have : (b + 1) * 2 ^ ℓ = b * 2 ^ ℓ + 2 ^ ℓ := by ring
              omega
            · intro n hn; simp only [blockIco, Finset.mem_Ico] at hn
              rw [hg_eq]; refine Finset.prod_congr rfl fun i _ => ?_
              have hne : H + 1 + n = s + (n - b * 2 ^ ℓ) := by dsimp only [s]; omega
              rw [hne]
          have hnorm_rew : ∀ x, ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 =
              ((2 ^ ℓ : ℕ) : ℝ) ^ 2 * ‖((2 ^ ℓ : ℕ) : ℂ)⁻¹ *
                ∑ t ∈ Finset.range (2 ^ ℓ), ∏ i : Fin k, f i (autoPow (T i) ((s + t : ℕ) : ℤ) x)‖ ^ 2 := by
            intro x
            rw [hblock_eq x, norm_mul, Complex.norm_natCast, mul_pow]
          simp_rw [hnorm_rew]
          rw [integral_const_mul]
          have hcast2 : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by push_cast; rfl
          rw [hcast2]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hint := hinterv μ T hT f hf_meas hf_bdd s ℓ
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hint 2
          rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), hcast2] at hsq
        have hsum_b : ((H : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
              ∫ x, ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 ∂μ ≤
            ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
              (C0 * ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j)) ^ 2 := by
          calc ((H : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
                ∫ x, ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 ∂μ
              ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ _b ∈ Finset.range (2 ^ (h - ℓ)),
                  ((2 : ℝ) ^ ℓ) ^ 2 *
                    (C0 * ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j)) ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hblock_int b) (by positivity)
            _ = (((H : ℝ) ^ 2)⁻¹ * ((2 ^ (h - ℓ) : ℕ) : ℝ) * ((2 : ℝ) ^ ℓ) ^ 2) *
                  (C0 * ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j)) ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ = ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
                  (C0 * ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j)) ^ 2 := by
                congr 1
                rw [hH_cast]; push_cast
                have hpow : (2 : ℝ) ^ (h - ℓ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ h := by
                  rw [← pow_add, Nat.sub_add_cancel (le_of_lt hℓlt)]
                have h2h : (2 : ℝ) ^ h ≠ 0 := by positivity
                calc (((2 : ℝ) ^ h) ^ 2)⁻¹ * (2 : ℝ) ^ (h - ℓ) * ((2 : ℝ) ^ ℓ) ^ 2
                    = (((2 : ℝ) ^ h) ^ 2)⁻¹ * ((2 : ℝ) ^ (h - ℓ) * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ ℓ := by ring
                  _ = (((2 : ℝ) ^ h) ^ 2)⁻¹ * (2 : ℝ) ^ h * (2 : ℝ) ^ ℓ := by rw [hpow]
                  _ = (2 : ℝ) ^ ℓ / (2 : ℝ) ^ h := by field_simp
        calc Real.sqrt (((H : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.range (2 ^ (h - ℓ)),
                ∫ x, ‖∑ n ∈ blockIco ℓ b, g (H + 1 + n) x‖ ^ 2 ∂μ)
            ≤ Real.sqrt (((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
                (C0 * ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j)) ^ 2) :=
              Real.sqrt_le_sqrt hsum_b
          _ = Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
                (C0 * ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hC0_pos.le
                (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)))]
          _ = C0 * Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
                ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j) := by ring
      -- Swap order of summation over `0 ≤ j ≤ ℓ < h`
      have hswap : ∑ ℓ ∈ Finset.range h,
            C0 * Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
              ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j) ≤
          4 * (C0 * Sh) := by
        have hrew1 : ∀ ℓ ∈ Finset.range h,
            C0 * Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
              ∑ j ∈ Finset.range (ℓ + 1), ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt (P j) =
            C0 * ∑ j ∈ Finset.range h,
              if j ≤ ℓ then
                Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) *
                  (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * Real.sqrt (P j))
              else 0 := by
          intro ℓ hℓ
          have hℓlt : ℓ < h := Finset.mem_range.mp hℓ
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range h).filter (fun j => j ≤ ℓ) = Finset.range (ℓ + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsq : Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) * ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) =
              Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) := by
            have h1 : Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) =
                (2 : ℝ) ^ j / (2 : ℝ) ^ ℓ := Real.mul_self_sqrt (by positivity)
            have h2 : Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) * Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) =
                Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) := by
              rw [← Real.sqrt_mul (by positivity)]
              congr 1; field_simp
            calc Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) * ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ)
                = Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) *
                    (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ)) := by
                  rw [h1]
              _ = Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) *
                    (Real.sqrt ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ h) * Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ)) := by
                  ring
              _ = Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) * Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) := by
                  rw [h2]
          rw [← mul_assoc, hsq, mul_assoc]
        rw [Finset.sum_congr rfl hrew1, ← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∀ j ∈ Finset.range h,
            (∑ ℓ ∈ Finset.range h,
              if j ≤ ℓ then
                Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) *
                  (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * Real.sqrt (P j))
              else 0) ≤
            4 * (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * Real.sqrt (P j)) := by
          intro j hj
          have hjh : j < h := Finset.mem_range.mp hj
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          have hrew2 : ∑ ℓ ∈ (Finset.range h).filter (fun ℓ => j ≤ ℓ),
                Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ ℓ) =
              ∑ d ∈ Finset.range (h - j), (1 / Real.sqrt 2) ^ d := by
            refine Finset.sum_nbij (fun ℓ => ℓ - j) ?_ ?_ ?_ ?_
            · intro ℓ hℓ; simp only [Finset.mem_filter, Finset.mem_range] at hℓ ⊢; omega
            · intro ℓ1 hℓ1 ℓ2 hℓ2 heq
              dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hℓ1 hℓ2; omega
            · intro d hd; simp only [Finset.mem_coe, Finset.mem_range] at hd
              exact ⟨j + d, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
            · intro ℓ hℓ
              have hjl : j ≤ ℓ := (Finset.mem_filter.mp hℓ).2
              have hdiv : (2 : ℝ) ^ j / (2 : ℝ) ^ ℓ = (1 / (2 : ℝ)) ^ (ℓ - j) := by
                rw [one_div, inv_pow, div_eq_mul_inv]
                have h2 : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ j * (2 : ℝ) ^ (ℓ - j) := by
                  rw [← pow_add, Nat.add_sub_cancel' hjl]
                rw [h2]; field_simp
              rw [hdiv, sqrt_pow_of_nonneg (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one]
          rw [hrew2]; exact geom_sum_inv_sqrt_two_le (h - j)
        calc C0 * ∑ j ∈ Finset.range h, ∑ ℓ ∈ Finset.range h, _
            ≤ C0 * ∑ j ∈ Finset.range h,
                4 * (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * Real.sqrt (P j)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hC0_pos.le
          _ = 4 * C0 * ∑ j ∈ Finset.range h,
                Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * Real.sqrt (P j) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ 4 * (C0 * Sh) := by
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              dsimp only [Sh]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ h))
                (fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hsqrt_le : Real.sqrt (∫ x, (∑ ℓ ∈ Finset.range h, R ℓ x) ^ 2 ∂μ) ≤ 4 * (C0 * Sh) :=
        hmink.trans ((Finset.sum_le_sum hR_l2).trans hswap)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
      linarith
    -- Combine `hAH_bound`, `hVh_bound`, and `hSh_sq`
    have hcomb : 48 * (∫ x, ‖multipleErgodicAvgAuto T f H x‖ ^ 2 ∂μ) + 72 * (∫ x, Vh h x ∂μ) ≤
        2352 * (C0 * Sh) ^ 2 := by linarith
    have hfin : 2352 * (C0 * Sh) ^ 2 ≤
        10000 * C0 ^ 2 * ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j := by
      have h1 : (C0 * Sh) ^ 2 = C0 ^ 2 * Sh ^ 2 := mul_pow C0 Sh 2
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hSh_sq (by positivity : 0 ≤ 2352 * C0 ^ 2)
      have hnn_sum : 0 ≤ ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (hP_nn j)
      nlinarith [sq_nonneg C0]
    exact hcomb.trans hfin
  -- Now sum `hB_int` over `h ≥ m` using `lintegral_tsum` and `ENNReal.tsum_comm`
  refine ⟨B, hB_meas, hB_nn, hpt, ?_⟩
  intro m
  have hmeas_term : ∀ h, AEMeasurable (fun x => if m ≤ h then ENNReal.ofReal (B h x) else 0) μ := fun h => by
    split_ifs
    · exact (ENNReal.continuous_ofReal.measurable.comp (hB_meas h)).aemeasurable
    · exact aemeasurable_const
  rw [lintegral_tsum hmeas_term]
  -- Bound each `h` term by a `tsum` over `j`
  have hterm_le : ∀ h : ℕ,
      (∫⁻ x, (if m ≤ h then ENNReal.ofReal (B h x) else 0) ∂μ) ≤
        ∑' j : ℕ, if m ≤ h ∧ j ≤ h then
          ENNReal.ofReal (10000 * C0 ^ 2) *
            ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j)
        else 0 := by
    intro h
    by_cases hmh : m ≤ h
    · simp only [hmh, ↓reduceIte, true_and]
      calc ∫⁻ x, ENNReal.ofReal (B h x) ∂μ
          ≤ ENNReal.ofReal (10000 * C0 ^ 2 *
              ∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j) := hB_int h
        _ = ENNReal.ofReal (10000 * C0 ^ 2) *
              ENNReal.ofReal (∑ j ∈ Finset.range (h + 1), Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (10000 * C0 ^ 2) *
              ∑ j ∈ Finset.range (h + 1), ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (hP_nn j)]
        _ = ∑ j ∈ Finset.range (h + 1),
              (if j ≤ h then ENNReal.ofReal (10000 * C0 ^ 2) *
                ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjh : j ≤ h := by rw [Finset.mem_range] at hj; omega
            simp [hjh]
        _ ≤ ∑' j : ℕ, if j ≤ h then ENNReal.ofReal (10000 * C0 ^ 2) *
              ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j) else 0 :=
            ENNReal.sum_le_tsum (Finset.range (h + 1))
    · simp [hmh]
  calc ∑' h : ℕ, ∫⁻ x, (if m ≤ h then ENNReal.ofReal (B h x) else 0) ∂μ
      ≤ ∑' h : ℕ, ∑' j : ℕ, if m ≤ h ∧ j ≤ h then
          ENNReal.ofReal (10000 * C0 ^ 2) *
            ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j)
        else 0 := ENNReal.tsum_le_tsum hterm_le
    _ = ∑' j : ℕ, ∑' h : ℕ, if m ≤ h ∧ j ≤ h then
          ENNReal.ofReal (10000 * C0 ^ 2) *
            ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j)
        else 0 := ENNReal.tsum_comm
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (40000 * C0 ^ 2) *
          ENNReal.ofReal (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        -- Sum over `h ≥ max m j`
        have hpart : ∀ N : ℕ,
            ∑ h ∈ Finset.range N, (if m ≤ h ∧ j ≤ h then
              ENNReal.ofReal (10000 * C0 ^ 2) *
                ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j)
            else 0) ≤
            ENNReal.ofReal (40000 * C0 ^ 2) *
              ENNReal.ofReal (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) := by
          intro N
          set h0 := max m j
          have hreal : ∑ h ∈ (Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h),
                Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) ≤
              4 * min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) := by
            have hfac : ∀ h ∈ (Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h),
                Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) =
                  Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h0) * (1 / Real.sqrt 2) ^ (h - h0) := by
              intro h hh
              have hh0 : h0 ≤ h := max_le (Finset.mem_filter.mp hh).2.1 (Finset.mem_filter.mp hh).2.2
              have hdiv : (2 : ℝ) ^ j / (2 : ℝ) ^ h =
                  ((2 : ℝ) ^ j / (2 : ℝ) ^ h0) * (1 / (2 : ℝ)) ^ (h - h0) := by
                rw [one_div, inv_pow]
                have h2 : (2 : ℝ) ^ h = (2 : ℝ) ^ h0 * (2 : ℝ) ^ (h - h0) := by
                  rw [← pow_add, Nat.add_sub_cancel' hh0]
                rw [h2]; field_simp
              rw [hdiv, Real.sqrt_mul (by positivity), sqrt_pow_of_nonneg (by positivity)]
              congr 2; rw [Real.sqrt_div (by positivity), Real.sqrt_one]
            rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
            have hgeom : ∑ h ∈ (Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h),
                (1 / Real.sqrt 2) ^ (h - h0) ≤ 4 := by
              have hsub : ((Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h)).image (fun h => h - h0) ⊆
                  Finset.range N := by
                intro d hd; rcases Finset.mem_image.mp hd with ⟨h, hh, rfl⟩
                have := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
                exact Finset.mem_range.mpr (by omega)
              have hinj : Set.InjOn (fun h => h - h0)
                  (((Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h)) : Set ℕ) := by
                intro a ha b hb heq
                dsimp only at heq
                have ha0 : h0 ≤ a := max_le (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
                have hb0 : h0 ≤ b := max_le (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
                omega
              calc ∑ h ∈ (Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h), (1 / Real.sqrt 2) ^ (h - h0)
                  = ∑ d ∈ ((Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h)).image (fun h => h - h0),
                      (1 / Real.sqrt 2) ^ d := (Finset.sum_image fun a ha b hb h => hinj ha hb h).symm
                _ ≤ ∑ d ∈ Finset.range N, (1 / Real.sqrt 2) ^ d :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
                _ ≤ 4 := geom_sum_inv_sqrt_two_le N
            have hmin : Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h0) =
                min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) := by
              have hmcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
              rw [hmcast]
              by_cases hjm : j ≤ m
              · have hh0 : h0 = m := max_eq_left hjm
                rw [hh0]
                have hle1 : Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ m) ≤ 1 := by
                  rw [Real.sqrt_le_one, div_le_one (by positivity)]
                  exact pow_le_pow_right₀ (by norm_num) hjm
                exact (min_eq_right hle1).symm
              · have hh0 : h0 = j := max_eq_right (by omega)
                rw [hh0, div_self (by positivity), Real.sqrt_one]
                have hge1 : 1 ≤ Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ m) := by
                  rw [Real.le_sqrt (by positivity) (by positivity), one_pow, one_le_div (by positivity)]
                  exact pow_le_pow_right₀ (by norm_num) (by omega)
                exact (min_eq_left hge1).symm
            rw [hmin, mul_comm]
            exact mul_le_mul_of_nonneg_right hgeom (by positivity)
          have hstep1 : ∑ h ∈ Finset.range N, (if m ≤ h ∧ j ≤ h then
                ENNReal.ofReal (10000 * C0 ^ 2) *
                  ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h) * P j)
              else 0) =
              ENNReal.ofReal (10000 * C0 ^ 2) *
                ENNReal.ofReal ((∑ h ∈ (Finset.range N).filter (fun h => m ≤ h ∧ j ≤ h),
                  Real.sqrt ((2 : ℝ) ^ j / (2 : ℝ) ^ h)) * P j) := by
            rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_mul,
              ENNReal.ofReal_sum_of_nonneg fun h _ => mul_nonneg (Real.sqrt_nonneg _) (hP_nn j)]
          rw [hstep1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_right hreal (hP_nn j)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10000 * C0 ^ 2)
          linarith
        exact ENNReal.tsum_le_of_sum_range_le hpart
    _ = ENNReal.ofReal (40000 * C0 ^ 2) *
          ∑' j : ℕ, ENNReal.ofReal
            (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) :=
        ENNReal.tsum_mul_left

/-- **Quantitative two-box quadratic variation bound (`BE:Theorem 6` on base `Y = X`):**
There exists `C_k > 0` depending only on `k ≥ 2` such that for every dyadic `M = 2^m`,
`∫ V_2^*(A; [M, ∞))^2 dμ ≤ C_k * ∑_{j=0}^∞ min(1, √(2^j / M)) * P_{2^j}`. -/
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
  obtain ⟨C_k, hC_pos, hbound⟩ := be_theorem_6_measurable_bound hk
  refine ⟨C_k, hC_pos, ?_⟩
  intro X _ μ _ T hT f hf_meas hf_bdd m
  obtain ⟨B, _, _, hpt, hint⟩ := hbound μ T hT f hf_meas hf_bdd
  exact (lintegral_mono (hpt m)).trans (hint m)

/-- **Headline Introduction Theorem 4 (`thm:introbox`):**
Let `T_1, ..., T_k` (`k ≥ 2`) be commuting probability-preserving automorphisms of `(X, μ)` and
`|f_i| ≤ 1` measurable. If `∑_{j=0}^∞ Γ_{1, 2^j}^2 * Γ_{2, 2^j}^2 < ∞`, then for almost every `x`:
1. `N⁻¹ ∑_{n=1}^N f_1(T_1^n x) ⋯ f_k(T_k^n x) → 0` as `N → ∞`, and
2. The sequence has finite quadratic variation `V_2^*(A; [1, ∞))(x) < ∞`. -/
theorem intro_thm_box {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 2 ≤ k) (T : Fin k → X ≃ᵐ X)
    (hT : CommutingAutomorphisms μ T) (f : Fin k → X → ℂ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_bdd : ∀ i x, ‖f i x‖ ≤ 1)
    (hsum : Summable (fun j : ℕ => twoBoxProd hk μ T f (2 ^ j))) :
    ∀ᵐ x ∂μ,
      Tendsto (fun N => multipleErgodicAvgAuto T f N x) atTop (𝓝 0) ∧
      quadVarStar (fun N => multipleErgodicAvgAuto T f N x) {N : ℕ | 1 ≤ N} < ⊤ := by
  obtain ⟨C_k, hC_pos, hbound⟩ := be_theorem_6_measurable_bound hk
  obtain ⟨B, hB_meas, hB_nn, hpt, hint⟩ := hbound μ T hT f hf_meas hf_bdd
  let P (j : ℕ) : ℝ := twoBoxProd hk μ T f (2 ^ j)
  have hP_nn : ∀ j, 0 ≤ P j := fun j => by dsimp only [P, twoBoxProd]; positivity
  let F (m : ℕ) (x : X) : ℝ≥0∞ := ∑' h : ℕ, if m ≤ h then ENNReal.ofReal (B h x) else 0
  have hF_meas : ∀ m, Measurable (F m) := fun m => by
    have hF_eq : F m = fun x => ⨆ N : ℕ, ∑ h ∈ Finset.range N,
        if m ≤ h then ENNReal.ofReal (B h x) else 0 :=
      funext fun x => ENNReal.tsum_eq_iSup_nat' (tendsto_atTop_atTop_of_monotone monotone_id fun n => ⟨n, le_rfl⟩)
    rw [hF_eq]
    refine Measurable.iSup fun N => Finset.measurable_sum _ fun h _ => ?_
    by_cases hmh : m ≤ h
    · simp only [hmh, ↓reduceIte]
      exact ENNReal.continuous_ofReal.measurable.comp (hB_meas h)
    · simp only [hmh, ↓reduceIte]; exact measurable_const
  -- Part 1: `F 0 x < ⊤` a.e., hence `quadVarStar < ⊤` a.e.
  have hF0_lt_top : ∀ᵐ x ∂μ, F 0 x < ⊤ := by
    refine ae_lt_top (hF_meas 0) ?_
    have hb0 := hint 0
    have htsum_lt : ∑' j : ℕ, ENNReal.ofReal
        (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ 0 : ℕ) : ℝ))) * P j) < ⊤ := by
      calc ∑' j : ℕ, ENNReal.ofReal (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ 0 : ℕ) : ℝ))) * P j)
          ≤ ∑' j : ℕ, ENNReal.ofReal (P j) := ENNReal.tsum_le_tsum fun j =>
            ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hP_nn j) (min_le_left _ _))
        _ = ENNReal.ofReal (∑' j : ℕ, P j) := (ENNReal.ofReal_tsum_of_nonneg hP_nn hsum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hprod_lt : ENNReal.ofReal C_k *
        ∑' j : ℕ, ENNReal.ofReal (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ 0 : ℕ) : ℝ))) * P j) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top htsum_lt
    exact (lt_of_le_of_lt hb0 hprod_lt).ne
  -- Part 2: `⨅ m, F m x = 0` a.e., via DCT on the RHS series
  let G (x : X) : ℝ≥0∞ := ⨅ m : ℕ, F m x
  have hG_meas : Measurable G := Measurable.iInf hF_meas
  have hG_int_zero : ∫⁻ x, G x ∂μ = 0 := by
    have hle : ∀ m : ℕ, ∫⁻ x, G x ∂μ ≤
        ENNReal.ofReal C_k *
          ENNReal.ofReal (∑' j : ℕ, min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) := by
      intro m
      have hsumm : Summable (fun j : ℕ => min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) :=
        Summable.of_nonneg_of_le
          (fun j => mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (hP_nn j))
          (fun j => mul_le_of_le_one_left (hP_nn j) (min_le_left _ _)) hsum
      have hG_le : ∀ x, G x ≤ F m x := fun x => iInf_le (fun m => F m x) m
      calc ∫⁻ x, G x ∂μ ≤ ∫⁻ x, F m x ∂μ := lintegral_mono hG_le
        _ ≤ ENNReal.ofReal C_k *
              ∑' j : ℕ, ENNReal.ofReal (min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) :=
            hint m
        _ = ENNReal.ofReal C_k *
              ENNReal.ofReal (∑' j : ℕ, min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) := by
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun j => mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (hP_nn j)) hsumm]
    have hrhs_tendsto : Tendsto (fun m : ℕ =>
        ∑' j : ℕ, min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htail_tendsto : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, P j) atTop (𝓝 (∑' j : ℕ, P j)) :=
        hsum.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop] at htail_tendsto
      obtain ⟨N, hN⟩ := htail_tendsto (ε / 2) (by linarith)
      have htail_lt : (∑' j : ℕ, P j) - ∑ j ∈ Finset.range N, P j < ε / 2 := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      -- Finite head tends to 0 as `m → ∞`
      have hhead_tendsto : Tendsto (fun m : ℕ =>
          ∑ j ∈ Finset.range N, min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) atTop (𝓝 0) := by
        have hterm : ∀ j : ℕ, Tendsto (fun m : ℕ =>
            min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) atTop (𝓝 0) := by
          intro j
          have hdiv : Tendsto (fun m : ℕ => (2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ)) atTop (𝓝 0) := by
            have hpow : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ)) atTop atTop := by
              have : (fun m : ℕ => ((2 ^ m : ℕ) : ℝ)) = fun m => (2 : ℝ) ^ m := by
                funext m; push_cast; rfl
              rw [this]
              exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
            exact tendsto_const_nhds.div_atTop hpow
          have hsq : Tendsto (fun m : ℕ => Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) atTop (𝓝 0) := by
            have h1 := (Real.continuous_sqrt.tendsto 0).comp hdiv
            simpa only [Function.comp_def, Real.sqrt_zero] using h1
          have hmin : Tendsto (fun m : ℕ => min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ)))) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hsq
          simpa using hmin.mul_const (P j)
        have hsum_tend : ∀ M : ℕ, Tendsto (fun m : ℕ =>
            ∑ j ∈ Finset.range M, min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j) atTop (𝓝 0) := by
          intro M; induction M with
          | zero => simp [tendsto_const_nhds]
          | succ M ih =>
            simp_rw [Finset.sum_range_succ]
            simpa using ih.add (hterm M)
        exact hsum_tend N
      rw [Metric.tendsto_atTop] at hhead_tendsto
      obtain ⟨M0, hM0⟩ := hhead_tendsto (ε / 2) (by linarith)
      refine ⟨M0, fun m hm => ?_⟩
      let a (j : ℕ) : ℝ := min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j
      have ha_nn : ∀ j, 0 ≤ a j := fun j => mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (hP_nn j)
      have ha_le : ∀ j, a j ≤ P j := fun j => mul_le_of_le_one_left (hP_nn j) (min_le_left _ _)
      have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nn ha_le hsum
      have hsplit_a : ∑' j : ℕ, a j = (∑ j ∈ Finset.range N, a j) + ∑' j : ℕ, a (j + N) :=
        (ha_sum.sum_add_tsum_nat_add N).symm
      have hsplit_P : ∑' j : ℕ, P j = (∑ j ∈ Finset.range N, P j) + ∑' j : ℕ, P (j + N) :=
        (hsum.sum_add_tsum_nat_add N).symm
      have htail_a : ∑' j : ℕ, a (j + N) ≤ ∑' j : ℕ, P (j + N) :=
        (ha_sum.comp_injective (add_left_injective N)).tsum_le_tsum (fun j => ha_le (j + N))
          (hsum.comp_injective (add_left_injective N))
      have hhead_lt : ∑ j ∈ Finset.range N, a j < ε / 2 := by
        have h1 := hM0 m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => ha_nn j)] at h1
        exact h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg ha_nn)]
      linarith
    have hrhs_enn : Tendsto (fun m : ℕ =>
        ENNReal.ofReal C_k *
          ENNReal.ofReal (∑' j : ℕ, min 1 (Real.sqrt ((2 ^ j : ℝ) / ((2 ^ m : ℕ) : ℝ))) * P j))
        atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hrhs_tendsto
      rw [ENNReal.ofReal_zero] at h1
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
    exact le_antisymm (ge_of_tendsto' hrhs_enn hle) bot_le
  have hG_zero : ∀ᵐ x ∂μ, G x = 0 :=
    (lintegral_eq_zero_iff hG_meas).mp hG_int_zero
  filter_upwards [hF0_lt_top, hG_zero] with x hF0x hGx
  refine ⟨?_, ?_⟩
  · -- `Tendsto (fun N => A N x) atTop (𝓝 0)`
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
    have hlt_inf : (⨅ m : ℕ, F m x) < ENNReal.ofReal (ε ^ 2) := by rwa [show (⨅ m : ℕ, F m x) = G x from rfl, hGx]
    obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt_inf
    refine ⟨2 ^ m, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hchain0 : ENNReal.ofReal (‖multipleErgodicAvgAuto T f N x‖ ^ 2) ≤
        quadVarStarSq (fun N => multipleErgodicAvgAuto T f N x) {N : ℕ | 2 ^ m ≤ N} := by
      let c0 : IncChain {N : ℕ | 2 ^ m ≤ N} 0 :=
        { idx := fun _ => N
          mem := fun _ => hN
          strictMono := fun a b hab => by exfalso; exact absurd hab (by omega) }
      unfold quadVarStarSq
      refine le_trans ?_ (le_iSup_of_le (0 : ℕ) (le_iSup_of_le c0 le_rfl))
      simp [c0]
    have hlt_sq : ENNReal.ofReal (‖multipleErgodicAvgAuto T f N x‖ ^ 2) < ENNReal.ofReal (ε ^ 2) :=
      lt_of_le_of_lt (hchain0.trans (hpt m x)) hm
    have hsq_lt : ‖multipleErgodicAvgAuto T f N x‖ ^ 2 < ε ^ 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hlt_sq
    nlinarith [norm_nonneg (multipleErgodicAvgAuto T f N x)]
  · -- `quadVarStar < ⊤`
    unfold quadVarStar
    have hsq_lt : quadVarStarSq (fun N => multipleErgodicAvgAuto T f N x) {N : ℕ | 1 ≤ N} < ⊤ := by
      have h0 := hpt 0 x
      simp only [pow_zero] at h0
      exact lt_of_le_of_lt h0 hF0x
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq_lt.ne

end

end JumpsMultipleErgodic.BoxTwoFaces
