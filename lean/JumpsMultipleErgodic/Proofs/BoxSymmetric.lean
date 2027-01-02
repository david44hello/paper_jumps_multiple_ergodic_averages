-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.BoxNorm
public import JumpsMultipleErgodic.Proofs.BoxTwoFaces

@[expose] public section

/-!
# Section 8.6 (`BE:Theorem 5` = `BE:thm:symmetriccube`): Symmetric finite box norms

Proves:
- Permutation and direction-inversion invariance of `Γ_L(g)` (`gammaBox_perm`, `gammaBox_inv`)
- Dyadic monotonicity `Γ_{2^(n+1)}(g) ≤ Γ_{2^n}(g)` (`gammaBox_dyadic_antitone`)
- Finite equivalence `c_k Γ_L(g) ≤ β_L(g) ≤ C_k Γ_L(g)` (`be_theorem_5_equiv`).
-/

namespace JumpsMultipleErgodic.BoxSymmetric

open MeasureTheory Finset Filter Topology JumpsMultipleErgodic.BoxNorm JumpsMultipleErgodic.BoxTwoFaces
open scoped ENNReal NNReal

noncomputable section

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

private lemma autoPow_symm_neg {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (h : ℤ) (x : X) :
    autoPow T.symm (-h) x = autoPow T h x := by
  cases h with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, neg_zero]
      rw [autoPow_zero, autoPow_zero]
    | succ m =>
      have hneg : -((Int.ofNat (m + 1)) : ℤ) = Int.negSucc m := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [hneg, autoPow_negSucc]
      change (T.symm).symm^[m + 1] x = autoPow T ((m + 1 : ℕ) : ℤ) x
      rw [autoPow_ofNat]
      simp only [MeasurableEquiv.symm_symm]
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg, autoPow_ofNat, autoPow_negSucc]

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
  · intro b x
    rw [zero_add, autoPow_zero]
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
    rw [autoPow_comm T (Ds 0) (hcomm 0) c (h 0),
      autoPow_shiftEquiv_comm T (fun j => Ds j.succ) (fun j => hcomm j.succ) c
        (fun j => h j.succ) x]

private lemma shiftEquiv_add {X : Type*} [MeasurableSpace X] {μ : Measure X} :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X), CommutingAutomorphisms μ Ds →
      ∀ (a b : Fin k → ℤ) (x : X),
        shiftEquiv Ds (a + b) x = shiftEquiv Ds a (shiftEquiv Ds b x)
  | 0, _, _, _, _, _ => rfl
  | n + 1, Ds, hD, a, b, x => by
    simp only [shiftEquiv, MeasurableEquiv.trans_apply, Pi.add_apply]
    have hD' : CommutingAutomorphisms μ (fun j => Ds j.succ) :=
      ⟨fun j => hD.measurePreserving j.succ, fun i j => hD.commute i.succ j.succ⟩
    have htail : (fun j : Fin n => a j.succ + b j.succ) =
        (fun j : Fin n => a j.succ) + (fun j : Fin n => b j.succ) := rfl
    rw [htail, shiftEquiv_add (fun j => Ds j.succ) hD' (fun j => a j.succ) (fun j => b j.succ) x,
      autoPow_add (Ds 0) (a 0) (b 0),
      autoPow_shiftEquiv_comm (Ds 0) (fun j => Ds j.succ) (fun j => hD.commute 0 j.succ)
        (b 0) (fun j => a j.succ)]

private def listShift {X : Type*} [MeasurableSpace X] (l : List (X ≃ᵐ X)) (x : X) : X :=
  l.foldr (fun T y => T y) x

private lemma listShift_perm {X : Type*} [MeasurableSpace X]
    {l₁ l₂ : List (X ≃ᵐ X)} (hp : l₁.Perm l₂)
    (hcomm : ∀ T ∈ l₁, ∀ S ∈ l₁, ∀ x : X, T (S x) = S (T x)) :
    ∀ x : X, listShift l₁ x = listShift l₂ x := by
  induction hp with
  | nil => intro _; rfl
  | cons a hp ih =>
    intro x
    simp only [listShift, List.foldr_cons]
    congr 1
    exact ih (fun T hT S hS => hcomm T (List.mem_cons_of_mem a hT) S (List.mem_cons_of_mem a hS)) x
  | swap a b l =>
    intro x
    simp only [listShift, List.foldr_cons]
    exact hcomm b List.mem_cons_self a (List.mem_cons_of_mem b List.mem_cons_self) _
  | trans hp₁ hp₂ ih₁ ih₂ =>
    intro x
    rw [ih₁ hcomm x]
    exact ih₂ (fun T hT S hS => hcomm T (hp₁.mem_iff.mpr hT) S (hp₁.mem_iff.mpr hS)) x

private lemma shiftEquiv_eq_listShift {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (h : Fin k → ℤ) (x : X),
      shiftEquiv Ds h x = listShift ((List.finRange k).map (fun j => autoPow (Ds j) (h j))) x
  | 0, _, _, _ => rfl
  | _ + 1, Ds, h, x => by
    simp only [shiftEquiv, MeasurableEquiv.trans_apply, List.finRange_succ, List.map_cons,
      List.map_map, listShift, List.foldr_cons]
    congr 1
    exact shiftEquiv_eq_listShift (fun j => Ds j.succ) (fun j => h j.succ) x

private lemma perm_finRange_map {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ((List.finRange k).map σ).Perm (List.finRange k) := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map σ.injective)
    (List.nodup_finRange k)).mpr ?_
  intro i
  simp only [List.mem_map, List.mem_finRange, iff_true, true_and]
  exact ⟨σ.symm i, σ.apply_symm_apply i⟩

private lemma shiftEquiv_comp_perm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (hD : CommutingAutomorphisms μ Ds)
    (σ : Equiv.Perm (Fin k)) (h : Fin k → ℤ) (x : X) :
    shiftEquiv (Ds ∘ σ) (h ∘ σ) x = shiftEquiv Ds h x := by
  rw [shiftEquiv_eq_listShift, shiftEquiv_eq_listShift]
  have hp : ((List.finRange k).map (fun j => autoPow (Ds (σ j)) (h (σ j)))).Perm
      ((List.finRange k).map (fun j => autoPow (Ds j) (h j))) := by
    have hmap : (List.finRange k).map (fun j => autoPow (Ds (σ j)) (h (σ j))) =
        ((List.finRange k).map σ).map (fun j => autoPow (Ds j) (h j)) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact (perm_finRange_map σ).map (fun j => autoPow (Ds j) (h j))
  refine listShift_perm hp ?_ x
  intro T hT S hS y
  rcases List.mem_map.mp hT with ⟨i, _, rfl⟩
  rcases List.mem_map.mp hS with ⟨j, _, rfl⟩
  exact autoPow_comm (Ds (σ i)) (Ds (σ j)) (hD.commute (σ i) (σ j)) (h (σ i)) (h (σ j)) y

private def boolSplitEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun ω := (ω 0, fun j => ω j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ω := by
    funext j
    refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by
    rcases p with ⟨b, ω'⟩
    exact Prod.ext (by simp) (by funext j; simp)

private lemma boolSplitEquiv_symm_apply {n : ℕ} (b : Bool) (ω' : Fin n → Bool) :
    (boolSplitEquiv n).symm (b, ω') = Fin.cons b ω' := rfl

private lemma card_filter_bool_eq_sum {k : ℕ} (ω : Fin k → Bool) :
    (Finset.univ.filter (fun j => ω j = true)).card =
      ∑ j : Fin k, if ω j = true then 1 else 0 := by
  simp [Finset.sum_boole]

private lemma card_filter_cons_false {n : ℕ} (ω' : Fin n → Bool) :
    (Finset.univ.filter (fun j : Fin (n + 1) => (Fin.cons false ω' : Fin (n + 1) → Bool) j = true)).card =
      (Finset.univ.filter (fun j : Fin n => ω' j = true)).card := by
  rw [card_filter_bool_eq_sum, card_filter_bool_eq_sum, Fin.sum_univ_succ]
  simp

private lemma card_filter_cons_true {n : ℕ} (ω' : Fin n → Bool) :
    (Finset.univ.filter (fun j : Fin (n + 1) => (Fin.cons true ω' : Fin (n + 1) → Bool) j = true)).card =
      1 + (Finset.univ.filter (fun j : Fin n => ω' j = true)).card := by
  rw [card_filter_bool_eq_sum, card_filter_bool_eq_sum, Fin.sum_univ_succ]
  simp

private lemma card_filter_comp_perm {k : ℕ} (ω : Fin k → Bool) (σ : Equiv.Perm (Fin k)) :
    (Finset.univ.filter (fun j : Fin k => (ω ∘ σ) j = true)).card =
      (Finset.univ.filter (fun j : Fin k => ω j = true)).card := by
  rw [card_filter_bool_eq_sum, card_filter_bool_eq_sum]
  exact Equiv.sum_comp σ (fun j => if ω j = true then 1 else 0)

private lemma iteratedMulDiff_eq_prod {X : Type*} [MeasurableSpace X] {μ : Measure X} :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X), CommutingAutomorphisms μ Ds →
      ∀ (h : Fin k → ℤ) (g : X → ℂ) (x : X),
        iteratedMulDiff Ds h g x =
          ∏ ω : Fin k → Bool,
            let z := g (shiftEquiv Ds (fun j => if ω j then h j else 0) x)
            if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then z else star z
  | 0, Ds, _, h, g, x => by
    simp only [iteratedMulDiff]
    rw [Fintype.prod_unique]
    simp [shiftEquiv]
  | n + 1, Ds, hD, h, g, x => by
    have hD' : CommutingAutomorphisms μ (fun j => Ds j.succ) :=
      ⟨fun j => hD.measurePreserving j.succ, fun i j => hD.commute i.succ j.succ⟩
    simp only [iteratedMulDiff, mulDiff]
    rw [iteratedMulDiff_eq_prod (fun j => Ds j.succ) hD' (fun j => h j.succ) g x,
      iteratedMulDiff_eq_prod (fun j => Ds j.succ) hD' (fun j => h j.succ) g
        (autoPow (Ds 0) (h 0) x)]
    symm
    rw [← Equiv.prod_comp (boolSplitEquiv n).symm]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun ω' _ => ?_
      dsimp only
      rw [boolSplitEquiv_symm_apply, card_filter_cons_false]
      simp only [shiftEquiv, MeasurableEquiv.trans_apply, Fin.cons_zero, Bool.false_eq_true,
        ↓reduceIte, autoPow_zero, Fin.cons_succ]
    · rw [star_prod]
      refine Finset.prod_congr rfl fun ω' _ => ?_
      dsimp only
      rw [boolSplitEquiv_symm_apply, card_filter_cons_true]
      simp only [shiftEquiv, MeasurableEquiv.trans_apply, Fin.cons_zero, ↓reduceIte,
        Fin.cons_succ]
      rw [autoPow_shiftEquiv_comm (Ds 0) (fun j => Ds j.succ) (fun j => hD.commute 0 j.succ)
        (h 0) (fun j => if ω' j = true then h j.succ else 0) x]
      set c := (Finset.univ.filter (fun j : Fin n => ω' j = true)).card
      by_cases hc : c % 2 = 0
      · have h1 : (1 + c) % 2 ≠ 0 := by omega
        simp [hc, h1]
      · have h1 : (1 + c) % 2 = 0 := by omega
        simp [hc, h1]

private lemma iteratedMulDiff_comp_perm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (hD : CommutingAutomorphisms μ Ds)
    (σ : Equiv.Perm (Fin k)) (h : Fin k → ℤ) (g : X → ℂ) (x : X) :
    iteratedMulDiff (Ds ∘ σ) (h ∘ σ) g x = iteratedMulDiff Ds h g x := by
  have hDσ : CommutingAutomorphisms μ (Ds ∘ σ) :=
    ⟨fun i => hD.measurePreserving (σ i), fun i j => hD.commute (σ i) (σ j)⟩
  rw [iteratedMulDiff_eq_prod (Ds ∘ σ) hDσ (h ∘ σ) g x, iteratedMulDiff_eq_prod Ds hD h g x]
  let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun ω => ω ∘ σ
      invFun := fun ω => ω ∘ σ.symm
      left_inv := fun ω => by funext j; simp
      right_inv := fun ω => by funext j; simp }
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hshift :
      shiftEquiv (Ds ∘ σ) (fun j => if (ω ∘ σ) j = true then (h ∘ σ) j else 0) x =
        shiftEquiv Ds (fun j => if ω j = true then h j else 0) x :=
    shiftEquiv_comp_perm Ds hD σ (fun j => if ω j = true then h j else 0) x
  simp only [e, Equiv.coe_fn_mk, card_filter_comp_perm ω σ, hshift]

private lemma iteratedMulDiff_eq_of_autoPow_eq {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (Ds₁ Ds₂ : Fin k → X ≃ᵐ X) (h₁ h₂ : Fin k → ℤ),
      (∀ j x, autoPow (Ds₁ j) (h₁ j) x = autoPow (Ds₂ j) (h₂ j) x) →
      ∀ (g : X → ℂ) (x : X),
        iteratedMulDiff Ds₁ h₁ g x = iteratedMulDiff Ds₂ h₂ g x
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, Ds₁, Ds₂, h₁, h₂, hEq, g, x => by
    simp only [iteratedMulDiff, mulDiff]
    have ih := iteratedMulDiff_eq_of_autoPow_eq
      (fun j => Ds₁ j.succ) (fun j => Ds₂ j.succ)
      (fun j => h₁ j.succ) (fun j => h₂ j.succ)
      (fun j => hEq j.succ) g
    rw [ih x, hEq 0 x, ih (autoPow (Ds₂ 0) (h₂ 0) x)]

private lemma mulDiff_comm {X : Type*} [MeasurableSpace X]
    (D₁ D₂ : X ≃ᵐ X) (hcomm : ∀ x, D₁ (D₂ x) = D₂ (D₁ x))
    (h₁ h₂ : ℤ) (g : X → ℂ) (x : X) :
    mulDiff D₁ h₁ (mulDiff D₂ h₂ g) x = mulDiff D₂ h₂ (mulDiff D₁ h₁ g) x := by
  simp only [mulDiff, star_mul, star_star]
  rw [autoPow_comm D₁ D₂ hcomm h₁ h₂ x]
  ring

private lemma mulDiff_iteratedMulDiff_comm {X : Type*} [MeasurableSpace X]
    (D : X ≃ᵐ X) :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X), (∀ j x, D (Ds j x) = Ds j (D x)) →
      ∀ (d : ℤ) (h : Fin k → ℤ) (g : X → ℂ) (x : X),
        mulDiff D d (iteratedMulDiff Ds h g) x = iteratedMulDiff Ds h (mulDiff D d g) x
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, Ds, hcomm, d, h, g, x => by
    simp only [iteratedMulDiff]
    rw [mulDiff_comm D (Ds 0) (hcomm 0) d (h 0)]
    have hfun : mulDiff D d (iteratedMulDiff (fun j => Ds j.succ) (fun j => h j.succ) g) =
        iteratedMulDiff (fun j => Ds j.succ) (fun j => h j.succ) (mulDiff D d g) := by
      funext y
      exact mulDiff_iteratedMulDiff_comm D (fun j => Ds j.succ) (fun j => hcomm j.succ)
        d (fun j => h j.succ) g y
    rw [hfun]

private lemma measurable_mulDiff {X : Type*} [MeasurableSpace X]
    (D : X ≃ᵐ X) (h : ℤ) {g : X → ℂ} (hg : Measurable g) :
    Measurable (mulDiff D h g) := by
  unfold mulDiff
  exact hg.mul (continuous_star.measurable.comp (hg.comp (autoPow D h).measurable))

private lemma norm_mulDiff_le_one {X : Type*} [MeasurableSpace X]
    (D : X ≃ᵐ X) (h : ℤ) {g : X → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (x : X) :
    ‖mulDiff D h g x‖ ≤ 1 := by
  unfold mulDiff
  rw [norm_mul, norm_star]
  have h1 := hg x
  have h2 := hg (autoPow D h x)
  have h1' : 0 ≤ ‖g x‖ := norm_nonneg _
  have h2' : 0 ≤ ‖g (autoPow D h x)‖ := norm_nonneg _
  nlinarith

private lemma measurable_iteratedMulDiff {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (h : Fin k → ℤ) {g : X → ℂ}, Measurable g →
      Measurable (iteratedMulDiff Ds h g)
  | 0, _, _, _, hg => hg
  | _ + 1, Ds, h, _, hg =>
      measurable_mulDiff (Ds 0) (h 0)
        (measurable_iteratedMulDiff (fun j => Ds j.succ) (fun j => h j.succ) hg)

private lemma norm_iteratedMulDiff_le_one {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (h : Fin k → ℤ) {g : X → ℂ}, (∀ x, ‖g x‖ ≤ 1) →
      ∀ x, ‖iteratedMulDiff Ds h g x‖ ≤ 1
  | 0, _, _, _, hg, x => hg x
  | _ + 1, Ds, h, _, hg, x =>
      norm_mulDiff_le_one (Ds 0) (h 0)
        (norm_iteratedMulDiff_le_one (fun j => Ds j.succ) (fun j => h j.succ) hg) x

private lemma integrable_iteratedMulDiff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (h : Fin k → ℤ)
    {g : X → ℂ} (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (iteratedMulDiff Ds h g) μ :=
  Integrable.of_bound (measurable_iteratedMulDiff Ds h hg_meas).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_iteratedMulDiff_le_one Ds h hg_bdd))

private lemma integral_re_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) :
    ∫ x, RCLike.re (f x) ∂μ = RCLike.re (∫ x, f x ∂μ) := by
  simpa only [RCLike.reCLM_apply] using (RCLike.reCLM (K := ℂ)).integral_comp_comm hf

private lemma sum_integrable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Integrable.of_bound (measurable_const (a := (0 : ℝ))).aestronglyMeasurable 0
      (Filter.Eventually.of_forall fun _ => by simp)
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_eq {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (sum_integrable s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-! ### Elementary real / complex / combinatorial helpers -/

private lemma triWeight_neg (L : ℕ) (h : ℤ) : triWeight L (-h) = triWeight L h := by
  simp [triWeight]

private lemma triWeight_nonneg (L : ℕ) (h : ℤ) : 0 ≤ triWeight L h :=
  le_max_left 0 _

private lemma triWeight_le_one (L : ℕ) (h : ℤ) : triWeight L h ≤ 1 := by
  unfold triWeight
  refine max_le zero_le_one ?_
  have h0 : 0 ≤ |(h : ℝ)| / (L : ℝ) := div_nonneg (abs_nonneg _) (Nat.cast_nonneg L)
  linarith

private lemma triWeight_mono {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) (h : ℤ) :
    triWeight L₁ h ≤ triWeight L₂ h := by
  unfold triWeight
  apply max_le_max_left 0
  have h1 : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have h12 : (L₁ : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL
  have hdiv : |(h : ℝ)| / (L₂ : ℝ) ≤ |(h : ℝ)| / (L₁ : ℝ) :=
    div_le_div_of_nonneg_left (abs_nonneg _) h1 h12
  linarith

private lemma re_mul_star_eq_norm_sq (z : ℂ) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
  have hre : 0 ≤ (z * star z).re := by
    change 0 ≤ (z * starRingEnd ℂ z).re
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him : (z * star z).im = 0 := by
    change (z * starRingEnd ℂ z).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have heq : z * star z = ((z * star z).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]; exact him
  have hnorm : ‖z * star z‖ = ‖z‖ ^ 2 := by
    rw [norm_mul, norm_star, sq]
  have hnorm2 : ‖((z * star z).re : ℂ)‖ = (z * star z).re := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
  change (z * star z).re = ‖z‖ ^ 2
  rw [← hnorm2, ← heq, hnorm]

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 + f j ^ 2 - 2 * (f i * f j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) + (∑ _i ∈ s, ∑ j ∈ s, f j ^ 2) -
            2 * (∑ i ∈ s, ∑ j ∈ s, f i * f j) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) + (s.card : ℝ) * (∑ j ∈ s, f j ^ 2) -
            2 * ((∑ i ∈ s, f i) * (∑ j ∈ s, f j)) := by
            congr 1
            · congr 1
              · simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
              · simp only [Finset.sum_const, nsmul_eq_mul]
            · congr 1
              simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by ring
  linarith

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le s z
  have h2 : ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (sq_sum_le_card_mul_sum_sq_real s (fun i => ‖z i‖))

private lemma card_diff_eq_triWeight (m : ℕ) (hm : 1 ≤ m) (d : ℤ) :
    ((Finset.univ.filter (fun p : Fin m × Fin m => (p.2.1 : ℤ) - (p.1.1 : ℤ) = d)).card : ℝ) =
      (m : ℝ) * triWeight m d := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  by_cases hlt : d.natAbs < m
  · set n := d.natAbs
    have hn_le : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_lt hlt)
    have hcard : (Finset.univ.filter
        (fun p : Fin m × Fin m => (p.2.1 : ℤ) - (p.1.1 : ℤ) = d)).card = m - n := by
      by_cases hd : 0 ≤ d
      · have hdn : d = (n : ℤ) := by omega
        symm
        calc m - n = (Finset.univ : Finset (Fin (m - n))).card := by simp
          _ = (Finset.univ.filter
              (fun p : Fin m × Fin m => (p.2.1 : ℤ) - (p.1.1 : ℤ) = d)).card := by
            refine Finset.card_bij
              (fun (i : Fin (m - n)) _ => (⟨i.1, by omega⟩, ⟨i.1 + n, by omega⟩))
              ?_ ?_ ?_
            · intro i _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · intro i₁ _ i₂ _ h
              have hfst := congrArg (fun p : Fin m × Fin m => p.1.1) h
              exact Fin.ext hfst
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨⟨p.1.1, by omega⟩, Finset.mem_univ _, ?_⟩
              exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
      · have hdn : d = -(n : ℤ) := by omega
        symm
        calc m - n = (Finset.univ : Finset (Fin (m - n))).card := by simp
          _ = (Finset.univ.filter
              (fun p : Fin m × Fin m => (p.2.1 : ℤ) - (p.1.1 : ℤ) = d)).card := by
            refine Finset.card_bij
              (fun (i : Fin (m - n)) _ => (⟨i.1 + n, by omega⟩, ⟨i.1, by omega⟩))
              ?_ ?_ ?_
            · intro i _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · intro i₁ _ i₂ _ h
              have hsnd := congrArg (fun p : Fin m × Fin m => p.2.1) h
              exact Fin.ext hsnd
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨⟨p.2.1, by omega⟩, Finset.mem_univ _, ?_⟩
              exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
    rw [hcard, Nat.cast_sub (le_of_lt hlt)]
    have habs : |(d : ℝ)| = (n : ℝ) := by
      by_cases hd : 0 ≤ d
      · have hdn : d = (n : ℤ) := by omega
        rw [hdn, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      · have hdn : d = -(n : ℤ) := by omega
        rw [hdn, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    have hnonneg : 0 ≤ 1 - |(d : ℝ)| / (m : ℝ) := by
      rw [habs, sub_nonneg, div_le_one hm_pos]
      exact hn_le
    unfold triWeight
    rw [max_eq_right hnonneg, habs]
    field_simp
  · have hempty : Finset.univ.filter
        (fun p : Fin m × Fin m => (p.2.1 : ℤ) - (p.1.1 : ℤ) = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _
      have hp1 := p.1.2
      have hp2 := p.2.2
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have habs : (m : ℝ) ≤ |(d : ℝ)| := by
      set n := d.natAbs
      have h1 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
      have h2 : |(d : ℝ)| = (n : ℝ) := by
        by_cases hd : 0 ≤ d
        · have hdn : d = (n : ℤ) := by omega
          rw [hdn, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
        · have hdn : d = -(n : ℤ) := by omega
          rw [hdn, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      linarith
    have hle : 1 - |(d : ℝ)| / (m : ℝ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hm_pos]
      exact habs
    unfold triWeight
    rw [max_eq_left hle, mul_zero]

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma max_zero_one_sub_sum_le_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) :
    max 0 (1 - ∑ i ∈ s, u i) ≤ ∏ i ∈ s, max 0 (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hU : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hus
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, max 0 (1 - u i) :=
      Finset.prod_nonneg fun i _ => le_max_left 0 _
    by_cases hpos : 0 ≤ 1 - (u a + ∑ i ∈ s, u i)
    · rw [max_eq_right hpos]
      have h1a : 0 ≤ 1 - u a := by linarith
      have h1U : 0 ≤ 1 - ∑ i ∈ s, u i := by linarith
      rw [max_eq_right h1a]
      have hstep1 : 1 - (u a + ∑ i ∈ s, u i) ≤ (1 - u a) * (1 - ∑ i ∈ s, u i) := by nlinarith
      have hstep2 : (1 - u a) * (1 - ∑ i ∈ s, u i) ≤ (1 - u a) * ∏ i ∈ s, max 0 (1 - u i) := by
        refine mul_le_mul_of_nonneg_left ?_ h1a
        have := ih hus
        rwa [max_eq_right h1U] at this
      exact hstep1.trans hstep2
    · push_neg at hpos
      rw [max_eq_left (le_of_lt hpos)]
      exact mul_nonneg (le_max_left 0 _) hprod_nonneg

/-! ### Rectangular cube box power and its identities -/

private def rectIntCube {k : ℕ} (M : Fin k → ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun j : Fin k => Finset.Ioo (-(M j : ℤ)) (M j : ℤ))

private def rectCubeBoxPow {k : ℕ} (M : Fin k → ℕ)
    (F : ((j : Fin k) → Fin (M j)) → ℂ) : ℝ :=
  ((∏ j : Fin k, (M j : ℝ)) ^ 2)⁻¹ *
    ∑ a0 : (j : Fin k) → Fin (M j), ∑ a1 : (j : Fin k) → Fin (M j),
      RCLike.re (∏ ω : Fin k → Bool,
        let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then F pt else star (F pt))

private def rectGammaPow {X : Type*} [MeasurableSpace X] {k : ℕ} (μ : Measure X)
    (Ds : Fin k → X ≃ᵐ X) (M : Fin k → ℕ) (g : X → ℂ) : ℝ :=
  ∫ x, rectCubeBoxPow M (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x)) ∂μ

private lemma integrable_rectCubeBoxPow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (M : Fin k → ℕ)
    {g : X → ℂ} (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x => rectCubeBoxPow M
      (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x))) μ := by
  unfold rectCubeBoxPow
  refine Integrable.const_mul ?_ _
  refine sum_integrable _ fun a0 _ => sum_integrable _ fun a1 _ => ?_
  have hmeas_prod : Measurable (fun x => ∏ ω : Fin k → Bool,
      let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
      if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
        g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
      else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) := by
    refine Finset.measurable_prod _ fun ω _ => ?_
    have hcomp : Measurable (fun x => g (shiftEquiv Ds
        (fun j => ((if ω j = true then a1 j else a0 j).1 : ℤ)) x)) :=
      hg_meas.comp (shiftEquiv Ds _).measurable
    by_cases hc : (Finset.univ.filter (fun j => ω j = true)).card % 2 = 0
    · simp only [hc, ↓reduceIte]; exact hcomp
    · simp only [hc, ↓reduceIte]; exact continuous_star.measurable.comp hcomp
  have hmeas_re : Measurable (fun x => RCLike.re (∏ ω : Fin k → Bool,
      let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
      if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
        g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
      else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)))) :=
    (RCLike.reCLM (K := ℂ)).continuous.measurable.comp hmeas_prod
  refine Integrable.of_bound hmeas_re.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  calc ‖RCLike.re (∏ ω : Fin k → Bool,
          let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
          if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
            g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
          else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)))‖
      ≤ ‖∏ ω : Fin k → Bool,
          let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
          if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
            g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
          else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))‖ :=
        RCLike.norm_re_le_norm _
    _ = ∏ ω : Fin k → Bool,
          ‖let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
          if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
            g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
          else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))‖ :=
        norm_prod _ _
    _ ≤ 1 := by
        refine prod_le_one_real Finset.univ (fun _ _ => norm_nonneg _) fun ω _ => ?_
        by_cases hc : (Finset.univ.filter (fun j => ω j = true)).card % 2 = 0
        · simpa [hc] using hg_bdd _
        · simpa [hc, norm_star] using hg_bdd _

private lemma rectGammaPow_eq_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (hD : CommutingAutomorphisms μ Ds)
    (M : Fin k → ℕ) (hM : ∀ j, 1 ≤ M j) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    rectGammaPow μ Ds M g =
      (∏ j : Fin k, (M j : ℝ))⁻¹ *
        ∑ h ∈ rectIntCube M,
          (∏ j : Fin k, triWeight (M j) (h j)) *
            RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
  unfold rectGammaPow rectCubeBoxPow
  dsimp only
  have hint_term : ∀ (a0 a1 : (j : Fin k) → Fin (M j)),
      Integrable (fun x => RCLike.re (∏ ω : Fin k → Bool,
        let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)))) μ := by
    intro a0 a1
    have hEq : (fun x => RCLike.re (∏ ω : Fin k → Bool,
        let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)))) =
        (fun x => RCLike.re (iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g
          (shiftEquiv Ds (fun j => ((a0 j).1 : ℤ)) x))) := by
      funext x
      congr 1
      rw [iteratedMulDiff_eq_prod Ds hD]
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hsh : shiftEquiv Ds (fun j => (((if ω j = true then a1 j else a0 j).1 : ℤ))) x =
          shiftEquiv Ds (fun j => if ω j = true then ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ) else 0)
            (shiftEquiv Ds (fun j => ((a0 j).1 : ℤ)) x) := by
        rw [← shiftEquiv_add Ds hD]
        have harg : (fun j => (((if ω j = true then a1 j else a0 j).1 : ℤ))) =
            (fun j => if ω j = true then ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ) else 0) +
              (fun j => ((a0 j).1 : ℤ)) := by
          funext j
          by_cases hω : ω j = true <;> simp [hω]
        rw [harg]
      simp only [hsh]
    rw [hEq]
    have hmeas : Measurable (fun x => RCLike.re (iteratedMulDiff Ds
        (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g
        (shiftEquiv Ds (fun j => ((a0 j).1 : ℤ)) x))) :=
      (RCLike.reCLM (K := ℂ)).continuous.measurable.comp
        ((measurable_iteratedMulDiff Ds _ hg_meas).comp (shiftEquiv Ds _).measurable)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    exact (RCLike.norm_re_le_norm _).trans (norm_iteratedMulDiff_le_one Ds _ hg_bdd _)
  rw [integral_const_mul]
  rw [integral_sum_eq _ (fun a0 _ => sum_integrable _ (fun a1 _ => hint_term a0 a1))]
  have hswap : ∀ a0 : (j : Fin k) → Fin (M j),
      ∫ x, ∑ a1 : (j : Fin k) → Fin (M j),
        RCLike.re (∏ ω : Fin k → Bool,
          let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
          if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
            g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
          else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) ∂μ =
      ∑ a1 : (j : Fin k) → Fin (M j),
        RCLike.re (∫ x, iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g x ∂μ) := by
    intro a0
    rw [integral_sum_eq _ (fun a1 _ => hint_term a0 a1)]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    have hpt : ∀ x, RCLike.re (∏ ω : Fin k → Bool,
        let pt : (j : Fin k) → Fin (M j) := fun j => if ω j then a1 j else a0 j
        if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then
          g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x)
        else star (g (shiftEquiv Ds (fun j => ((pt j).1 : ℤ)) x))) =
        RCLike.re (iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g
          (shiftEquiv Ds (fun j => ((a0 j).1 : ℤ)) x)) := by
      intro x
      congr 1
      rw [iteratedMulDiff_eq_prod Ds hD]
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hsh : shiftEquiv Ds (fun j => (((if ω j = true then a1 j else a0 j).1 : ℤ))) x =
          shiftEquiv Ds (fun j => if ω j = true then ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ) else 0)
            (shiftEquiv Ds (fun j => ((a0 j).1 : ℤ)) x) := by
        rw [← shiftEquiv_add Ds hD]
        have harg : (fun j => (((if ω j = true then a1 j else a0 j).1 : ℤ))) =
            (fun j => if ω j = true then ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ) else 0) +
              (fun j => ((a0 j).1 : ℤ)) := by
          funext j
          by_cases hω : ω j = true <;> simp [hω]
        rw [harg]
      simp only [hsh]
    simp_rw [hpt]
    have hmp := measurePreserving_shiftEquiv Ds hD.measurePreserving (fun j => ((a0 j).1 : ℤ))
    rw [hmp.integral_comp (shiftEquiv Ds _).measurableEmbedding
      (fun y => RCLike.re (iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g y))]
    exact integral_re_eq (integrable_iteratedMulDiff Ds _ hg_meas hg_bdd)
  simp_rw [hswap]
  let φ : (((j : Fin k) → Fin (M j)) × ((j : Fin k) → Fin (M j))) → (Fin k → ℤ) :=
    fun p j => ((p.2 j).1 : ℤ) - ((p.1 j).1 : ℤ)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (((j : Fin k) → Fin (M j)) × ((j : Fin k) → Fin (M j)))),
      φ p ∈ rectIntCube M := by
    intro p _
    rw [rectIntCube, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Ioo]
    have h1 := (p.1 j).2
    have h2 := (p.2 j).2
    dsimp only [φ]
    omega
  have hsum_eq :
      ∑ a0 : (j : Fin k) → Fin (M j), ∑ a1 : (j : Fin k) → Fin (M j),
        RCLike.re (∫ x, iteratedMulDiff Ds (fun j => ((a1 j).1 : ℤ) - ((a0 j).1 : ℤ)) g x ∂μ) =
      ∑ h ∈ rectIntCube M,
        (∏ j : Fin k, (M j : ℝ) * triWeight (M j) (h j)) *
          RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
    rw [← Fintype.sum_prod_type (fun p : (((j : Fin k) → Fin (M j)) × ((j : Fin k) → Fin (M j))) =>
      RCLike.re (∫ x, iteratedMulDiff Ds (φ p) g x ∂μ))]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun p => RCLike.re (∫ x, iteratedMulDiff Ds (φ p) g x ∂μ))]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hconst : ∑ p ∈ Finset.univ.filter (fun p => φ p = h),
        RCLike.re (∫ x, iteratedMulDiff Ds (φ p) g x ∂μ) =
        ((Finset.univ.filter (fun p => φ p = h)).card : ℝ) *
          RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
      calc ∑ p ∈ Finset.univ.filter (fun p => φ p = h),
            RCLike.re (∫ x, iteratedMulDiff Ds (φ p) g x ∂μ)
          = ∑ _p ∈ Finset.univ.filter (fun p => φ p = h),
            RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [(Finset.mem_filter.mp hp).2]
        _ = ((Finset.univ.filter (fun p => φ p = h)).card : ℝ) *
            RCLike.re (∫ x, iteratedMulDiff Ds h g x ∂μ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    have hcard : (Finset.univ.filter (fun p => φ p = h)).card =
        ∏ j : Fin k, (Finset.univ.filter
          (fun r : Fin (M j) × Fin (M j) => (r.2.1 : ℤ) - (r.1.1 : ℤ) = h j)).card := by
      rw [← Fintype.card_piFinset]
      refine Finset.card_bij
        (fun p _ j => (p.1 j, p.2 j))
        ?_ ?_ ?_
      · intro p hp
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp hp).2 j⟩
      · intro p₁ _ p₂ _ heq
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · exact congrArg Prod.fst (congrFun heq j)
        · exact congrArg Prod.snd (congrFun heq j)
      · intro q hq
        rw [Fintype.mem_piFinset] at hq
        refine ⟨(fun j => (q j).1, fun j => (q j).2), ?_, by funext j; rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, funext fun j => (Finset.mem_filter.mp (hq j)).2⟩
    rw [hcard, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => card_diff_eq_triWeight (M j) (hM j) (h j)
  rw [hsum_eq]
  have hP_ne : (∏ j : Fin k, (M j : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have : 0 < M j := by have := hM j; omega
    exact Nat.cast_ne_zero.mpr (by omega)
  simp_rw [Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hP_ne, mul_one]

private lemma rectGammaPow_eq_gammaBoxPow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (hD : CommutingAutomorphisms μ Ds)
    (L : ℕ) (hL : 1 ≤ L) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    rectGammaPow μ Ds (fun _ => L) g = gammaBoxPow μ Ds L g := by
  rw [rectGammaPow_eq_sum Ds hD (fun _ => L) (fun _ => hL) g hg_meas hg_bdd]
  have hL0 : L ≠ 0 := by omega
  simp [gammaBoxPow, hL0, rectIntCube, intCube]

private lemma rectGammaPow_perm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X) (hD : CommutingAutomorphisms μ Ds)
    (σ : Equiv.Perm (Fin k)) (M : Fin k → ℕ) (hM : ∀ j, 1 ≤ M j) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    rectGammaPow μ (Ds ∘ σ) (M ∘ σ) g = rectGammaPow μ Ds M g := by
  have hDσ : CommutingAutomorphisms μ (Ds ∘ σ) :=
    ⟨fun i => hD.measurePreserving (σ i), fun i j => hD.commute (σ i) (σ j)⟩
  rw [rectGammaPow_eq_sum (Ds ∘ σ) hDσ (M ∘ σ) (fun j => hM (σ j)) g hg_meas hg_bdd,
    rectGammaPow_eq_sum Ds hD M hM g hg_meas hg_bdd]
  have hprod : (∏ j : Fin k, ((M ∘ σ) j : ℝ)) = ∏ j : Fin k, (M j : ℝ) :=
    Equiv.prod_comp σ (fun j => (M j : ℝ))
  rw [hprod]
  congr 1
  symm
  refine Finset.sum_bij (fun h _ => h ∘ σ) ?_ ?_ ?_ ?_
  · intro h hh
    rw [rectIntCube, Fintype.mem_piFinset] at hh ⊢
    intro j
    exact hh (σ j)
  · intro h₁ _ h₂ _ heq
    funext j
    have := congrFun heq (σ.symm j)
    simpa using this
  · intro h' hh'
    refine ⟨h' ∘ σ.symm, ?_, by funext j; simp⟩
    rw [rectIntCube, Fintype.mem_piFinset] at hh' ⊢
    intro j
    simpa using hh' (σ.symm j)
  · intro h _
    have htri : (∏ j : Fin k, triWeight ((M ∘ σ) j) ((h ∘ σ) j)) =
        ∏ j : Fin k, triWeight (M j) (h j) :=
      Equiv.prod_comp σ (fun j => triWeight (M j) (h j))
    rw [htri]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (iteratedMulDiff_comp_perm Ds hD σ h g x).symm

/-! ### Coordinate-0 factorization and block-splitting monotonicity -/

private def depSplitEquiv {n : ℕ} (M : Fin (n + 1) → ℕ) :
    ((j : Fin (n + 1)) → Fin (M j)) ≃ Fin (M 0) × ((j : Fin n) → Fin (M j.succ)) where
  toFun a := (a 0, fun j => a j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by
    funext j
    refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by
    rcases p with ⟨u, a'⟩
    exact Prod.ext (by simp) (by funext j; simp)

private lemma depSplitEquiv_symm_apply {n : ℕ} (M : Fin (n + 1) → ℕ)
    (u : Fin (M 0)) (a' : (j : Fin n) → Fin (M j.succ)) :
    (depSplitEquiv M).symm (u, a') = Fin.cons u a' := rfl

private def faceProd {n : ℕ} (M : Fin (n + 1) → ℕ)
    (F : ((j : Fin (n + 1)) → Fin (M j)) → ℂ)
    (a0' a1' : (j : Fin n) → Fin (M j.succ)) (u : Fin (M 0)) : ℂ :=
  ∏ ω' : Fin n → Bool,
    let pt : (j : Fin (n + 1)) → Fin (M j) :=
      Fin.cons u (fun j => if ω' j then a1' j else a0' j)
    if ((Finset.univ.filter (fun j => ω' j = true)).card % 2 = 0) then F pt else star (F pt)

private lemma rectCubeBoxPow_eq_sum_norm_sq {n : ℕ} (M : Fin (n + 1) → ℕ)
    (F : ((j : Fin (n + 1)) → Fin (M j)) → ℂ) :
    rectCubeBoxPow M F =
      ((∏ j : Fin (n + 1), (M j : ℝ)) ^ 2)⁻¹ *
        ∑ a0' : (j : Fin n) → Fin (M j.succ), ∑ a1' : (j : Fin n) → Fin (M j.succ),
          ‖∑ u : Fin (M 0), faceProd M F a0' a1' u‖ ^ 2 := by
  unfold rectCubeBoxPow
  congr 1
  rw [← Equiv.sum_comp (depSplitEquiv M).symm]
  simp_rw [← Equiv.sum_comp (depSplitEquiv M).symm]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a0' _ => ?_
  conv_lhs =>
    arg 2; ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1' _ => ?_
  have hterm : ∀ (u v : Fin (M 0)),
      RCLike.re (∏ ω : Fin (n + 1) → Bool,
        let pt : (j : Fin (n + 1)) → Fin (M j) :=
          fun j => if ω j then (depSplitEquiv M).symm (v, a1') j else (depSplitEquiv M).symm (u, a0') j
        if ((Finset.univ.filter (fun j => ω j = true)).card % 2 = 0) then F pt else star (F pt)) =
      RCLike.re (faceProd M F a0' a1' u * star (faceProd M F a0' a1' v)) := by
    intro u v
    congr 1
    rw [← Equiv.prod_comp (boolSplitEquiv n).symm, Fintype.prod_prod_type, Fintype.prod_bool,
      mul_comm]
    congr 1
    · unfold faceProd
      refine Finset.prod_congr rfl fun ω' _ => ?_
      dsimp only
      rw [boolSplitEquiv_symm_apply, depSplitEquiv_symm_apply, depSplitEquiv_symm_apply,
        card_filter_cons_false]
      have hpt : (fun j : Fin (n + 1) =>
          if (Fin.cons false ω' : Fin (n + 1) → Bool) j = true then
            (Fin.cons v a1' : (j : Fin (n + 1)) → Fin (M j)) j
          else (Fin.cons u a0' : (j : Fin (n + 1)) → Fin (M j)) j) =
          (Fin.cons u (fun j => if ω' j = true then a1' j else a0' j) :
            (j : Fin (n + 1)) → Fin (M j)) := by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp
      rw [hpt]
    · unfold faceProd
      rw [star_prod]
      refine Finset.prod_congr rfl fun ω' _ => ?_
      dsimp only
      rw [boolSplitEquiv_symm_apply, depSplitEquiv_symm_apply, depSplitEquiv_symm_apply,
        card_filter_cons_true]
      have hpt : (fun j : Fin (n + 1) =>
          if (Fin.cons true ω' : Fin (n + 1) → Bool) j = true then
            (Fin.cons v a1' : (j : Fin (n + 1)) → Fin (M j)) j
          else (Fin.cons u a0' : (j : Fin (n + 1)) → Fin (M j)) j) =
          (Fin.cons v (fun j => if ω' j = true then a1' j else a0' j) :
            (j : Fin (n + 1)) → Fin (M j)) := by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp
      rw [hpt]
      set c := (Finset.univ.filter (fun j : Fin n => ω' j = true)).card
      by_cases hc : c % 2 = 0
      · have h1 : (1 + c) % 2 ≠ 0 := by omega
        simp [hc, h1]
      · have h1 : (1 + c) % 2 = 0 := by omega
        simp [hc, h1]
  simp_rw [hterm]
  simp_rw [← map_sum (RCLike.re (K := ℂ))]
  have hmul : (∑ u : Fin (M 0), ∑ v : Fin (M 0),
      faceProd M F a0' a1' u * star (faceProd M F a0' a1' v)) =
      (∑ u : Fin (M 0), faceProd M F a0' a1' u) *
        star (∑ v : Fin (M 0), faceProd M F a0' a1' v) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  rw [hmul, re_mul_star_eq_norm_sq]

private lemma rectCubeBoxPow_nonneg {n : ℕ} (M : Fin (n + 1) → ℕ)
    (F : ((j : Fin (n + 1)) → Fin (M j)) → ℂ) :
    0 ≤ rectCubeBoxPow M F := by
  rw [rectCubeBoxPow_eq_sum_norm_sq]
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma rectGammaPow_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (Ds : Fin (n + 1) → X ≃ᵐ X) (M : Fin (n + 1) → ℕ) (g : X → ℂ) :
    0 ≤ rectGammaPow μ Ds M g :=
  integral_nonneg fun _ => rectCubeBoxPow_nonneg M _

private def blockEquiv (q m : ℕ) : Fin q × Fin m ≃ Fin (q * m) where
  toFun p := ⟨p.1.1 * m + p.2.1, by
    have h1 := p.1.2
    have h2 := p.2.2
    nlinarith⟩
  invFun u := (⟨u.1 / m, Nat.div_lt_of_lt_mul (by linarith [u.2])⟩,
               ⟨u.1 % m, Nat.mod_lt _ (by
                 by_contra h
                 have hm0 : m = 0 := by omega
                 have hqm : q * m = 0 := by rw [hm0, mul_zero]
                 have hu := u.2
                 omega)⟩)
  left_inv p := by
    rcases p with ⟨⟨t, ht⟩, ⟨r, hr⟩⟩
    have hm : 0 < m := by omega
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp
      rw [add_comm, Nat.add_mul_div_right r t hm, Nat.div_eq_of_lt hr, zero_add]
    · dsimp
      rw [add_comm, Nat.add_mul_mod_self_right r t m, Nat.mod_eq_of_lt hr]
  right_inv u := by
    rcases u with ⟨u, hu⟩
    have hm : 0 < m := by
      by_contra h
      have : m = 0 := by omega
      subst this; simp at hu
    exact Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod u m)

private def faceProdCons {n : ℕ} (L : ℕ) (M' : Fin n → ℕ)
    (F : ((j : Fin (n + 1)) → Fin ((Fin.cons L M' : Fin (n + 1) → ℕ) j)) → ℂ)
    (a0' a1' : (j : Fin n) → Fin (M' j)) (u : Fin L) : ℂ :=
  faceProd (Fin.cons L M' : Fin (n + 1) → ℕ) F a0' a1' u

private lemma rectCubeBoxPow_cons_eq_sum_norm_sq {n : ℕ} (L : ℕ) (M' : Fin n → ℕ)
    (F : ((j : Fin (n + 1)) → Fin ((Fin.cons L M' : Fin (n + 1) → ℕ) j)) → ℂ) :
    rectCubeBoxPow (Fin.cons L M' : Fin (n + 1) → ℕ) F =
      ((∏ j : Fin (n + 1), ((Fin.cons L M' : Fin (n + 1) → ℕ) j : ℝ)) ^ 2)⁻¹ *
        ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
          ‖∑ u : Fin L, faceProdCons L M' F a0' a1' u‖ ^ 2 :=
  rectCubeBoxPow_eq_sum_norm_sq (Fin.cons L M' : Fin (n + 1) → ℕ) F

private lemma rectGammaPow_mul_le_head {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (Ds : Fin (n + 1) → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (M' : Fin n → ℕ) (q m : ℕ) (hq : 1 ≤ q)
    (g : X → ℂ) (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    rectGammaPow μ Ds (Fin.cons (q * m) M') g ≤ rectGammaPow μ Ds (Fin.cons m M') g := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hpoint : ∀ x : X,
      rectCubeBoxPow (Fin.cons (q * m) M')
        (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x)) ≤
      (q : ℝ)⁻¹ * ∑ t : Fin q,
        rectCubeBoxPow (Fin.cons m M')
          (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
            (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) := by
    intro x
    rw [rectCubeBoxPow_cons_eq_sum_norm_sq]
    simp_rw [rectCubeBoxPow_cons_eq_sum_norm_sq]
    have hprod_eq : (∏ j : Fin (n + 1), ((Fin.cons (q * m) M' : Fin (n + 1) → ℕ) j : ℝ)) =
        (q : ℝ) * ∏ j : Fin (n + 1), ((Fin.cons m M' : Fin (n + 1) → ℕ) j : ℝ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_mul, mul_assoc]
    rw [hprod_eq, mul_pow, mul_inv]
    have hface : ∀ (a0' a1' : (j : Fin n) → Fin (M' j)) (t : Fin q) (r : Fin m),
        faceProdCons (q * m) M'
          (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x))
          a0' a1' (blockEquiv q m (t, r)) =
        faceProdCons m M'
          (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
            (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x)))
          a0' a1' r := by
      intro a0' a1' t r
      unfold faceProdCons faceProd
      refine Finset.prod_congr rfl fun ω' _ => ?_
      dsimp only
      let a_ω : (i : Fin n) → Fin (M' i) := fun i => if ω' i then a1' i else a0' i
      let s1 : X := autoPow (Ds 0) ((blockEquiv q m (t, r)).1 : ℤ)
        (shiftEquiv (fun j => Ds j.succ) (fun j => ((a_ω j).1 : ℤ)) x)
      let s2 : X := autoPow (Ds 0) (r.1 : ℤ)
        (shiftEquiv (fun j => Ds j.succ) (fun j => ((a_ω j).1 : ℤ))
          (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))
      have hsh : s1 = s2 := by
        dsimp only [s1, s2]
        have hval : ((blockEquiv q m (t, r)).1 : ℤ) = (r.1 : ℤ) + ((t.1 * m : ℕ) : ℤ) := by
          dsimp only [blockEquiv, Equiv.coe_fn_mk]
          omega
        rw [hval, autoPow_add,
          autoPow_shiftEquiv_comm (Ds 0) (fun j => Ds j.succ) (fun j => hD.commute 0 j.succ)]
      change (if ((Finset.univ.filter (fun j => ω' j = true)).card % 2 = 0) then g s1 else star (g s1)) =
        (if ((Finset.univ.filter (fun j => ω' j = true)).card % 2 = 0) then g s2 else star (g s2))
      rw [hsh]
    have hcs : ∀ (a0' a1' : (j : Fin n) → Fin (M' j)),
        ‖∑ u : Fin (q * m), faceProdCons (q * m) M'
          (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x)) a0' a1' u‖ ^ 2 ≤
        (q : ℝ) * ∑ t : Fin q,
          ‖∑ r : Fin m, faceProdCons m M'
            (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
              (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r‖ ^ 2 := by
      intro a0' a1'
      rw [← Equiv.sum_comp (blockEquiv q m), Fintype.sum_prod_type]
      simp_rw [hface a0' a1']
      simpa [Finset.card_univ, Fintype.card_fin] using
        norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin q))
          (fun t => ∑ r : Fin m, faceProdCons m M'
            (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
              (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r)
    have hsum_le :
        ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
          ‖∑ u : Fin (q * m), faceProdCons (q * m) M'
            (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x)) a0' a1' u‖ ^ 2 ≤
        (q : ℝ) * ∑ t : Fin q,
          ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
            ‖∑ r : Fin m, faceProdCons m M'
              (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
                (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r‖ ^ 2 := by
      calc ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
            ‖∑ u : Fin (q * m), faceProdCons (q * m) M'
              (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x)) a0' a1' u‖ ^ 2
          ≤ ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
            (q : ℝ) * ∑ t : Fin q,
              ‖∑ r : Fin m, faceProdCons m M'
                (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
                  (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r‖ ^ 2 :=
            Finset.sum_le_sum fun a0' _ => Finset.sum_le_sum fun a1' _ => hcs a0' a1'
        _ = (q : ℝ) * ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
              ∑ t : Fin q,
                ‖∑ r : Fin m, faceProdCons m M'
                  (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
                    (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
        _ = (q : ℝ) * ∑ t : Fin q,
              ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
                ‖∑ r : Fin m, faceProdCons m M'
                  (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
                    (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r‖ ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext a1'
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
    have hconst_nonneg :
        0 ≤ ((q : ℝ) ^ 2)⁻¹ * ((∏ j : Fin (n + 1), ((Fin.cons m M' : Fin (n + 1) → ℕ) j : ℝ)) ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (inv_nonneg.mpr (sq_nonneg _))
    calc ((q : ℝ) ^ 2)⁻¹ * ((∏ j : Fin (n + 1), ((Fin.cons m M' : Fin (n + 1) → ℕ) j : ℝ)) ^ 2)⁻¹ *
          ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
            ‖∑ u : Fin (q * m), faceProdCons (q * m) M'
              (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x)) a0' a1' u‖ ^ 2
        ≤ ((q : ℝ) ^ 2)⁻¹ * ((∏ j : Fin (n + 1), ((Fin.cons m M' : Fin (n + 1) → ℕ) j : ℝ)) ^ 2)⁻¹ *
          ((q : ℝ) * ∑ t : Fin q,
            ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
              ‖∑ r : Fin m, faceProdCons m M'
                (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
                  (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le hconst_nonneg
      _ = (q : ℝ)⁻¹ * ∑ t : Fin q,
            ((∏ j : Fin (n + 1), ((Fin.cons m M' : Fin (n + 1) → ℕ) j : ℝ)) ^ 2)⁻¹ *
              ∑ a0' : (j : Fin n) → Fin (M' j), ∑ a1' : (j : Fin n) → Fin (M' j),
                ‖∑ r : Fin m, faceProdCons m M'
                  (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
                    (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) a0' a1' r‖ ^ 2 := by
          rw [← Finset.mul_sum]
          have hq_inv : ((q : ℝ) ^ 2)⁻¹ * (q : ℝ) = (q : ℝ)⁻¹ := by
            rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
          rw [← hq_inv]
          ring
  have hint_lhs : Integrable (fun x => rectCubeBoxPow (Fin.cons (q * m) M')
      (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x))) μ :=
    integrable_rectCubeBoxPow Ds (Fin.cons (q * m) M') hg_meas hg_bdd
  have hint_shift : ∀ t : Fin q,
      Integrable (fun x => rectCubeBoxPow (Fin.cons m M')
        (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
          (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x)))) μ := by
    intro t
    let gt : X → ℂ := fun y => g (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) y)
    have hgt_meas : Measurable gt := hg_meas.comp (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ)).measurable
    have hgt_bdd : ∀ y, ‖gt y‖ ≤ 1 := fun y => hg_bdd _
    have hEq : (fun x => rectCubeBoxPow (Fin.cons m M')
        (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
          (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x)))) =
        (fun x => rectCubeBoxPow (Fin.cons m M')
          (fun a => gt (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) x))) := by
      funext x
      congr 1
      funext a
      dsimp only [gt]
      rw [autoPow_shiftEquiv_comm (Ds 0) Ds (fun j => hD.commute 0 j)]
    rw [hEq]
    exact integrable_rectCubeBoxPow Ds (Fin.cons m M') hgt_meas hgt_bdd
  have hint_rhs : Integrable (fun x => (q : ℝ)⁻¹ * ∑ t : Fin q,
      rectCubeBoxPow (Fin.cons m M')
        (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
          (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x)))) μ :=
    (sum_integrable _ fun t _ => hint_shift t).const_mul _
  calc rectGammaPow μ Ds (Fin.cons (q * m) M') g
      ≤ ∫ x, (q : ℝ)⁻¹ * ∑ t : Fin q,
          rectCubeBoxPow (Fin.cons m M')
            (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
              (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) ∂μ :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = (q : ℝ)⁻¹ * ∑ t : Fin q,
          ∫ x, rectCubeBoxPow (Fin.cons m M')
            (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ))
              (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ) x))) ∂μ := by
        rw [integral_const_mul, integral_sum_eq _ fun t _ => hint_shift t]
    _ = (q : ℝ)⁻¹ * ∑ _t : Fin q, rectGammaPow μ Ds (Fin.cons m M') g := by
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have hmp := measurePreserving_autoPow (hD.measurePreserving 0) ((t.1 * m : ℕ) : ℤ)
        exact hmp.integral_comp (autoPow (Ds 0) ((t.1 * m : ℕ) : ℤ)).measurableEmbedding
          (fun y => rectCubeBoxPow (Fin.cons m M')
            (fun a => g (shiftEquiv Ds (fun j => ((a j).1 : ℤ)) y)))
    _ = rectGammaPow μ Ds (Fin.cons m M') g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]

private lemma update_comp_swap_zero {n : ℕ} (M : Fin (n + 1) → ℕ) (i0 : Fin (n + 1)) (c : ℕ) :
    Function.update M i0 c ∘ Equiv.swap (0 : Fin (n + 1)) i0 =
      Fin.cons c (fun j : Fin n => M (Equiv.swap (0 : Fin (n + 1)) i0 j.succ)) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro r
    have hne : Equiv.swap (0 : Fin (n + 1)) i0 r.succ ≠ i0 := by
      intro heq
      have h0 : Equiv.swap (0 : Fin (n + 1)) i0 0 = i0 := Equiv.swap_apply_left 0 i0
      have hinj := (Equiv.swap (0 : Fin (n + 1)) i0).injective (heq.trans h0.symm)
      exact Fin.succ_ne_zero r hinj
    simp [Function.update_of_ne hne]

private lemma rectGammaPow_mul_le_update {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (Ds : Fin (n + 1) → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (M : Fin (n + 1) → ℕ) (hM : ∀ j, 1 ≤ M j)
    (i0 : Fin (n + 1)) (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    rectGammaPow μ Ds (Function.update M i0 (q * m)) g ≤
      rectGammaPow μ Ds (Function.update M i0 m) g := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0
  have hDσ : CommutingAutomorphisms μ (Ds ∘ σ) :=
    ⟨fun i => hD.measurePreserving (σ i), fun i j => hD.commute (σ i) (σ j)⟩
  have hM1 : ∀ j, 1 ≤ Function.update M i0 (q * m) j := by
    intro j
    by_cases hj : j = i0
    · subst hj; simp; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · simp [hj, hM j]
  have hM2 : ∀ j, 1 ≤ Function.update M i0 m j := by
    intro j
    by_cases hj : j = i0
    · subst hj; simp [hm]
    · simp [hj, hM j]
  have hσ1 : Function.update M i0 (q * m) ∘ σ =
      Fin.cons (q * m) (fun j : Fin n => M (σ j.succ)) :=
    update_comp_swap_zero M i0 (q * m)
  have hσ2 : Function.update M i0 m ∘ σ =
      Fin.cons m (fun j : Fin n => M (σ j.succ)) :=
    update_comp_swap_zero M i0 m
  rw [← rectGammaPow_perm Ds hD σ (Function.update M i0 (q * m)) hM1 g hg_meas hg_bdd,
    ← rectGammaPow_perm Ds hD σ (Function.update M i0 m) hM2 g hg_meas hg_bdd,
    hσ1, hσ2]
  exact rectGammaPow_mul_le_head (Ds ∘ σ) hDσ (fun j => M (σ j.succ)) q m hq g hg_meas hg_bdd

/-! ### Dimension-splitting and general scale comparison for `k ≥ 2` -/

private lemma sum_rectIntCube_cons {n : ℕ} (L : ℕ) (M' : Fin n → ℕ) (f : (Fin (n + 1) → ℤ) → ℝ) :
    ∑ h ∈ rectIntCube (Fin.cons L M'), f h =
      ∑ d ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), ∑ h' ∈ rectIntCube M', f (Fin.cons d h') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hd, hh'⟩
    rw [rectIntCube, Fintype.mem_piFinset] at hh' ⊢
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa using hd
    · intro i; simpa using hh' i
  · intro p₁ _ p₂ _ heq
    refine Prod.ext ?_ (funext fun i => ?_)
    · simpa using congrFun heq 0
    · simpa using congrFun heq i.succ
  · intro h hh
    rw [rectIntCube, Fintype.mem_piFinset] at hh
    refine ⟨(h 0, fun i => h i.succ), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa using hh 0
    · rw [rectIntCube, Fintype.mem_piFinset]
      intro i; simpa using hh i.succ
    · funext j; refine Fin.cases ?_ ?_ j <;> simp
  · intro _ _; rfl

private lemma rectGammaPow_cons_mul_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (Ds : Fin (n + 1) → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (L : ℕ) (hL : 1 ≤ L)
    (M' : Fin n → ℕ) (hM' : ∀ j, 1 ≤ M' j) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    (L : ℝ) * rectGammaPow μ Ds (Fin.cons L M') g =
      ∑ d ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        triWeight L d * rectGammaPow μ (fun j => Ds j.succ) M' (mulDiff (Ds 0) d g) := by
  have hM : ∀ j, 1 ≤ (Fin.cons L M' : Fin (n + 1) → ℕ) j := by
    intro j; refine Fin.cases ?_ ?_ j
    · simpa using hL
    · intro i; simpa using hM' i
  have hD' : CommutingAutomorphisms μ (fun j => Ds j.succ) :=
    ⟨fun j => hD.measurePreserving j.succ, fun i j => hD.commute i.succ j.succ⟩
  rw [rectGammaPow_eq_sum Ds hD (Fin.cons L M') hM g hg_meas hg_bdd]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul]
  rw [sum_rectIntCube_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [rectGammaPow_eq_sum (fun j => Ds j.succ) hD' M' hM' (mulDiff (Ds 0) d g)
    (measurable_mulDiff (Ds 0) d hg_meas) (norm_mulDiff_le_one (Ds 0) d hg_bdd)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hdiff : iteratedMulDiff Ds (Fin.cons d h') g =
      iteratedMulDiff (fun j => Ds j.succ) h' (mulDiff (Ds 0) d g) := by
    funext x
    change mulDiff (Ds 0) ((Fin.cons d h' : Fin (n + 1) → ℤ) 0)
      (iteratedMulDiff (fun j => Ds j.succ) (fun j => (Fin.cons d h' : Fin (n + 1) → ℤ) j.succ) g) x =
      iteratedMulDiff (fun j => Ds j.succ) h' (mulDiff (Ds 0) d g) x
    have htail : (fun j : Fin n => (Fin.cons d h' : Fin (n + 1) → ℤ) j.succ) = h' := by
      funext j; simp
    rw [Fin.cons_zero, htail]
    exact mulDiff_iteratedMulDiff_comm (Ds 0) (fun j => Ds j.succ)
      (fun j => hD.commute 0 j.succ) d h' g x
  rw [hdiff]
  ring

private lemma rectGammaPow_scale_le_head {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (Ds : Fin (n + 2) → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (M' : Fin (n + 1) → ℕ) (hM' : ∀ j, 1 ≤ M' j)
    (L₁ L₂ : ℕ) (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    (L₁ : ℝ) * rectGammaPow μ Ds (Fin.cons L₁ M') g ≤
      (L₂ : ℝ) * rectGammaPow μ Ds (Fin.cons L₂ M') g := by
  have hL₂ : 1 ≤ L₂ := hL₁.trans hL
  rw [rectGammaPow_cons_mul_eq Ds hD L₁ hL₁ M' hM' g hg_meas hg_bdd,
    rectGammaPow_cons_mul_eq Ds hD L₂ hL₂ M' hM' g hg_meas hg_bdd]
  have hsub : Finset.Ioo (-(L₁ : ℤ)) (L₁ : ℤ) ⊆ Finset.Ioo (-(L₂ : ℤ)) (L₂ : ℤ) := by
    intro d hd
    rw [Finset.mem_Ioo] at hd ⊢
    omega
  calc ∑ d ∈ Finset.Ioo (-(L₁ : ℤ)) (L₁ : ℤ),
        triWeight L₁ d * rectGammaPow μ (fun j => Ds j.succ) M' (mulDiff (Ds 0) d g)
      ≤ ∑ d ∈ Finset.Ioo (-(L₁ : ℤ)) (L₁ : ℤ),
        triWeight L₂ d * rectGammaPow μ (fun j => Ds j.succ) M' (mulDiff (Ds 0) d g) := by
        refine Finset.sum_le_sum fun d _ => ?_
        exact mul_le_mul_of_nonneg_right (triWeight_mono hL₁ hL d)
          (rectGammaPow_nonneg (fun j => Ds j.succ) M' _)
    _ ≤ ∑ d ∈ Finset.Ioo (-(L₂ : ℤ)) (L₂ : ℤ),
        triWeight L₂ d * rectGammaPow μ (fun j => Ds j.succ) M' (mulDiff (Ds 0) d g) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ?_
        exact mul_nonneg (triWeight_nonneg L₂ d)
          (rectGammaPow_nonneg (fun j => Ds j.succ) M' _)

private lemma rectGammaPow_le_two_mul_update {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (Ds : Fin (n + 2) → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (M : Fin (n + 2) → ℕ) (hM : ∀ j, 1 ≤ M j)
    (i0 : Fin (n + 2)) (m L : ℕ) (hm : 1 ≤ m) (hmL : m ≤ L) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    rectGammaPow μ Ds (Function.update M i0 L) g ≤
      2 * rectGammaPow μ Ds (Function.update M i0 m) g := by
  have hL : 1 ≤ L := hm.trans hmL
  set q : ℕ := L / m + 1
  have hq : 1 ≤ q := Nat.le_add_left 1 (L / m)
  have hqm_eq : q * m = m * (L / m) + m := by
    dsimp only [q]; ring
  have hL_le_qm : L ≤ q * m := by
    have hdm : m * (L / m) + L % m = L := Nat.div_add_mod L m
    have hmod : L % m < m := Nat.mod_lt L (by omega)
    omega
  have hqm_le_2L : q * m ≤ 2 * L := by
    have hdm : m * (L / m) ≤ L := Nat.mul_div_le L m
    omega
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i0
  have hDσ : CommutingAutomorphisms μ (Ds ∘ σ) :=
    ⟨fun i => hD.measurePreserving (σ i), fun i j => hD.commute (σ i) (σ j)⟩
  have hML : ∀ j, 1 ≤ Function.update M i0 L j := by
    intro j; by_cases hj : j = i0 <;> simp [hj, hL, hM j]
  have hMqm : ∀ j, 1 ≤ Function.update M i0 (q * m) j := by
    intro j; by_cases hj : j = i0
    · subst hj; simp; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · simp [hj, hM j]
  have hσL : Function.update M i0 L ∘ σ =
      Fin.cons L (fun j : Fin (n + 1) => M (σ j.succ)) :=
    update_comp_swap_zero M i0 L
  have hσqm : Function.update M i0 (q * m) ∘ σ =
      Fin.cons (q * m) (fun j : Fin (n + 1) => M (σ j.succ)) :=
    update_comp_swap_zero M i0 (q * m)
  have hscale : (L : ℝ) * rectGammaPow μ Ds (Function.update M i0 L) g ≤
      ((q * m : ℕ) : ℝ) * rectGammaPow μ Ds (Function.update M i0 (q * m)) g := by
    rw [← rectGammaPow_perm Ds hD σ (Function.update M i0 L) hML g hg_meas hg_bdd,
      ← rectGammaPow_perm Ds hD σ (Function.update M i0 (q * m)) hMqm g hg_meas hg_bdd,
      hσL, hσqm]
    exact rectGammaPow_scale_le_head (Ds ∘ σ) hDσ (fun j => M (σ j.succ))
      (fun j => hM (σ j.succ)) L (q * m) hL hL_le_qm g hg_meas hg_bdd
  have hmul : rectGammaPow μ Ds (Function.update M i0 (q * m)) g ≤
      rectGammaPow μ Ds (Function.update M i0 m) g :=
    rectGammaPow_mul_le_update Ds hD M hM i0 q m hq hm g hg_meas hg_bdd
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hqm_real : ((q * m : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hqm_le_2L
  have hnonneg : 0 ≤ rectGammaPow μ Ds (Function.update M i0 (q * m)) g :=
    rectGammaPow_nonneg Ds _ g
  have h1 : (L : ℝ) * rectGammaPow μ Ds (Function.update M i0 L) g ≤
      2 * (L : ℝ) * rectGammaPow μ Ds (Function.update M i0 m) g := by
    calc (L : ℝ) * rectGammaPow μ Ds (Function.update M i0 L) g
        ≤ ((q * m : ℕ) : ℝ) * rectGammaPow μ Ds (Function.update M i0 (q * m)) g := hscale
      _ ≤ (2 * (L : ℝ)) * rectGammaPow μ Ds (Function.update M i0 (q * m)) g :=
          mul_le_mul_of_nonneg_right hqm_real hnonneg
      _ ≤ (2 * (L : ℝ)) * rectGammaPow μ Ds (Function.update M i0 m) g :=
          mul_le_mul_of_nonneg_left hmul (by linarith)
  nlinarith

/-! ### Decomposition of `betaBoxPow` and `gammaBoxPow` along coordinate `0` -/

private def JTerm {X : Type*} [MeasurableSpace X] {m : ℕ} (μ : Measure X)
    (Ds : Fin (m + 1) → X ≃ᵐ X) (L : ℕ) (g : X → ℂ) (h' : Fin m → ℤ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ h0 ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
    triWeight L h0 * RCLike.re (∫ x, iteratedMulDiff Ds (Fin.cons h0 h') g x ∂μ)

private lemma JTerm_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : ℕ} (Ds : Fin (m + 1) → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (L : ℕ) (hL : 1 ≤ L) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (h' : Fin m → ℤ) :
    0 ≤ JTerm μ Ds L g h' := by
  let Ds1 : Fin 1 → X ≃ᵐ X := fun _ => Ds 0
  have hD1 : CommutingAutomorphisms μ Ds1 :=
    ⟨fun _ => hD.measurePreserving 0, fun _ _ _ => rfl⟩
  let G : X → ℂ := iteratedMulDiff (fun j => Ds j.succ) h' g
  have hG_meas : Measurable G :=
    measurable_iteratedMulDiff (fun j => Ds j.succ) h' hg_meas
  have hG_bdd : ∀ x, ‖G x‖ ≤ 1 :=
    norm_iteratedMulDiff_le_one (fun j => Ds j.succ) h' hg_bdd
  have hEq : rectGammaPow μ Ds1 (fun _ => L) G = JTerm μ Ds L g h' := by
    rw [rectGammaPow_eq_sum Ds1 hD1 (fun _ => L) (fun _ => hL) G hG_meas hG_bdd]
    unfold JTerm
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    congr 1
    symm
    refine Finset.sum_bij (fun h0 _ (_ : Fin 1) => h0) ?_ ?_ ?_ ?_
    · intro h0 hh0
      rw [rectIntCube, Fintype.mem_piFinset]
      intro _; exact hh0
    · intro a₁ _ a₂ _ heq
      exact congrFun heq 0
    · intro h1 hh1
      rw [rectIntCube, Fintype.mem_piFinset] at hh1
      refine ⟨h1 0, hh1 0, ?_⟩
      funext j
      have hj : j = 0 := Fin.eq_zero j
      rw [hj]
    · intro h0 _
      simp only [Fin.prod_univ_one]
      congr 2
  rw [← hEq]
  exact rectGammaPow_nonneg Ds1 (fun _ => L) G

private lemma rectGammaPow_cons_const_eq_sum_J {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : ℕ} (Ds : Fin (m + 1) → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (L r : ℕ) (hL : 1 ≤ L) (hr : 1 ≤ r) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    rectGammaPow μ Ds (Fin.cons L (fun _ : Fin m => r)) g =
      ((r : ℝ) ^ m)⁻¹ * ∑ h' ∈ intCube m r,
        (∏ j : Fin m, triWeight r (h' j)) * JTerm μ Ds L g h' := by
  have hM : ∀ j : Fin (m + 1), 1 ≤ (Fin.cons L (fun _ : Fin m => r) : Fin (m + 1) → ℕ) j := by
    intro j; refine Fin.cases ?_ ?_ j
    · simpa using hL
    · intro _; simpa using hr
  rw [rectGammaPow_eq_sum Ds hD (Fin.cons L (fun _ : Fin m => r)) hM g hg_meas hg_bdd]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [sum_rectIntCube_cons, Finset.sum_comm]
  change ((L : ℝ) * (r : ℝ) ^ m)⁻¹ * ∑ h' ∈ intCube m r,
      ∑ h0 ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        (∏ j : Fin (m + 1),
          triWeight ((Fin.cons L (fun _ : Fin m => r) : Fin (m + 1) → ℕ) j)
            ((Fin.cons h0 h' : Fin (m + 1) → ℤ) j)) *
          RCLike.re (∫ x, iteratedMulDiff Ds (Fin.cons h0 h') g x ∂μ) = _
  rw [mul_inv, mul_comm ((L : ℝ)⁻¹) (((r : ℝ) ^ m)⁻¹), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  unfold JTerm
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h0 _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private lemma betaBoxPow_eq_sum_J {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} (hk : 1 ≤ m + 1) (Ds : Fin (m + 1) → X ≃ᵐ X) (L : ℕ) (hL : 1 ≤ L) (g : X → ℂ) :
    betaBoxPow hk μ Ds L g =
      ((L : ℝ) ^ m)⁻¹ * ∑ h' ∈ intCube m L,
        max 0 (1 - (∑ j : Fin m, |(h' j : ℝ)|) / (L : ℝ)) * JTerm μ Ds L g h' := by
  have hL0 : L ≠ 0 := by omega
  unfold betaBoxPow
  simp only [hL0, ↓reduceIte]
  have hcube : intCube (m + 1) L = rectIntCube (Fin.cons L (fun _ : Fin m => L)) := by
    unfold intCube rectIntCube
    congr 1
    funext j
    refine Fin.cases ?_ ?_ j <;> simp
  rw [hcube, sum_rectIntCube_cons, Finset.sum_comm]
  change ((L : ℝ) ^ (m + 1))⁻¹ * ∑ h' ∈ intCube m L,
      ∑ h0 ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        triWeight L ((Fin.cons h0 h' : Fin (m + 1) → ℤ) ⟨0, hk⟩) *
        max 0 (1 - (∑ j : Fin (m + 1), if j.1 = 0 then (0 : ℝ) else |((Fin.cons h0 h' : Fin (m + 1) → ℤ) j : ℝ)|) /
          (L : ℝ)) *
          RCLike.re (∫ x, iteratedMulDiff Ds (Fin.cons h0 h') g x ∂μ) = _
  rw [pow_succ, mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  unfold JTerm
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h0 _ => ?_
  have h0_eq : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
  have hsum_abs : (∑ j : Fin (m + 1), if j.1 = 0 then (0 : ℝ) else |((Fin.cons h0 h' : Fin (m + 1) → ℤ) j : ℝ)|) =
      ∑ j : Fin m, |(h' j : ℝ)| := by
    rw [Fin.sum_univ_succ]
    simp
  rw [h0_eq, Fin.cons_zero, hsum_abs]
  ring

/-! ### Main theorems -/

/-- Permutation invariance of `Γ_L(g)`: permuting the `k` commuting directions leaves `Γ_L(g)`
unchanged (`BE:Theorem 5`). -/
theorem gammaBox_perm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (σ : Equiv.Perm (Fin k)) (L : ℕ) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    gammaBox μ (Ds ∘ σ) L g = gammaBox μ Ds L g := by
  unfold gammaBox
  congr 2
  by_cases hL : L = 0
  · simp [gammaBoxPow, hL]
  · have hL1 : 1 ≤ L := by omega
    have hDσ : CommutingAutomorphisms μ (Ds ∘ σ) :=
      ⟨fun i => hD.measurePreserving (σ i), fun i j => hD.commute (σ i) (σ j)⟩
    rw [← rectGammaPow_eq_gammaBoxPow (Ds ∘ σ) hDσ L hL1 g hg_meas hg_bdd,
      ← rectGammaPow_eq_gammaBoxPow Ds hD L hL1 g hg_meas hg_bdd]
    exact rectGammaPow_perm Ds hD σ (fun _ => L) (fun _ => hL1) g hg_meas hg_bdd

/-- Direction-inversion invariance of `Γ_L(g)`: replacing any direction `D_i` by `D_i⁻¹` leaves
`Γ_L(g)` unchanged (`BE:Theorem 5`). -/
theorem gammaBox_inv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (i0 : Fin k) (L : ℕ) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    gammaBox μ (Function.update Ds i0 (Ds i0).symm) L g = gammaBox μ Ds L g := by
  unfold gammaBox
  congr 2
  by_cases hL : L = 0
  · simp [gammaBoxPow, hL]
  · unfold gammaBoxPow
    simp only [hL, ↓reduceIte]
    congr 1
    refine Finset.sum_bij (fun h _ => Function.update h i0 (-(h i0))) ?_ ?_ ?_ ?_
    · intro h hh
      rw [intCube, Fintype.mem_piFinset] at hh ⊢
      intro j
      by_cases hj : j = i0
      · subst hj
        have h0 := hh j
        rw [Finset.mem_Ioo] at h0 ⊢
        simp only [Function.update_self]
        omega
      · simpa [Function.update_of_ne hj] using hh j
    · intro h₁ _ h₂ _ heq
      funext j
      by_cases hj : j = i0
      · subst hj
        have h0 := congrFun heq j
        simp only [Function.update_self] at h0
        omega
      · have h0 := congrFun heq j
        simpa [Function.update_of_ne hj] using h0
    · intro h' hh'
      refine ⟨Function.update h' i0 (-(h' i0)), ?_, ?_⟩
      · rw [intCube, Fintype.mem_piFinset] at hh' ⊢
        intro j
        by_cases hj : j = i0
        · subst hj
          have h0 := hh' j
          rw [Finset.mem_Ioo] at h0 ⊢
          simp only [Function.update_self]
          omega
        · simpa [Function.update_of_ne hj] using hh' j
      · funext j
        by_cases hj : j = i0
        · subst hj; simp
        · simp [Function.update_of_ne hj]
    · intro h _
      have htri : (∏ j : Fin k, triWeight L (h j)) =
          ∏ j : Fin k, triWeight L (Function.update h i0 (-(h i0)) j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i0
        · subst hj; simp [triWeight_neg]
        · simp [Function.update_of_ne hj]
      rw [htri]
      congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine iteratedMulDiff_eq_of_autoPow_eq
        (Function.update Ds i0 (Ds i0).symm) Ds
        h (Function.update h i0 (-(h i0))) ?_ g x
      intro j y
      by_cases hj : j = i0
      · subst hj
        simp only [Function.update_self]
        have := autoPow_symm_neg (Ds j) (-(h j)) y
        simpa using this
      · simp [Function.update_of_ne hj]

/-- Dyadic monotonicity of `Γ_{2^n}(g)` (`BE:Theorem 5`, `L4476-L4487`):
for every commuting system of automorphisms, bounded measurable `g`, and `n : ℕ`,
`Γ_{2^(n+1)}(g) ≤ Γ_{2^n}(g)`. -/
theorem gammaBox_dyadic_antitone {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} (Ds : Fin k → X ≃ᵐ X)
    (hD : CommutingAutomorphisms μ Ds) (g : X → ℂ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    Antitone (fun n : ℕ => gammaBox μ Ds (2 ^ n) g) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold gammaBox
  refine Real.rpow_le_rpow (le_max_left 0 _) (max_le_max_left 0 ?_) (by positivity)
  set L : ℕ := 2 ^ n
  have hL : 1 ≤ L := Nat.one_le_pow n 2 (by omega)
  have h2L : 2 ^ (n + 1) = 2 * L := by
    dsimp only [L]
    rw [pow_succ']
  rw [h2L]
  cases k with
  | zero =>
    have hL0 : L ≠ 0 := by omega
    have h2L0 : 2 * L ≠ 0 := by omega
    simp only [gammaBoxPow, hL0, h2L0, ↓reduceIte, pow_zero, inv_one, one_mul,
      Fin.prod_univ_zero]
    have hcube1 : intCube 0 (2 * L) = {Fin.elim0} := by
      ext f
      simp only [intCube, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
    have hcube2 : intCube 0 L = {Fin.elim0} := by
      ext f
      simp only [intCube, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
    rw [hcube1, hcube2]
  | succ m =>
    have h2L1 : 1 ≤ 2 * L := by omega
    rw [← rectGammaPow_eq_gammaBoxPow Ds hD (2 * L) h2L1 g hg_meas hg_bdd,
      ← rectGammaPow_eq_gammaBoxPow Ds hD L hL g hg_meas hg_bdd]
    let doubleBox : ℕ → Fin (m + 1) → ℕ := fun r j => if j.1 < r then L else 2 * L
    have hstep : ∀ r : ℕ, r ≤ m + 1 →
        rectGammaPow μ Ds (doubleBox 0) g ≤ rectGammaPow μ Ds (doubleBox r) g := by
      intro r hr
      induction r with
      | zero => exact le_refl _
      | succ r ih =>
        have hprev := ih (by omega)
        let i0 : Fin (m + 1) := ⟨r, by omega⟩
        have hM : ∀ j, 1 ≤ doubleBox r j := by
          intro j; dsimp only [doubleBox]; split_ifs <;> omega
        have heq1 : doubleBox r = Function.update (doubleBox r) i0 (2 * L) := by
          funext j
          by_cases hj : j = i0
          · subst hj; simp [doubleBox, i0]
          · simp [Function.update_of_ne hj]
        have heq2 : doubleBox (r + 1) = Function.update (doubleBox r) i0 L := by
          funext j
          by_cases hj : j = i0
          · subst hj; simp [doubleBox, i0]
          · have hne : j.1 ≠ r := fun h => hj (Fin.ext h)
            simp only [Function.update_of_ne hj, doubleBox]
            have hiff : (j.1 < r + 1) ↔ (j.1 < r) := by omega
            simp [hiff]
        have hdrop : rectGammaPow μ Ds (doubleBox r) g ≤
            rectGammaPow μ Ds (doubleBox (r + 1)) g := by
          rw [heq1, heq2]
          exact rectGammaPow_mul_le_update Ds hD (doubleBox r) hM i0 2 L (by omega) hL
            g hg_meas hg_bdd
        exact hprev.trans hdrop
    have h0 : doubleBox 0 = fun _ => 2 * L := by
      funext j; simp [doubleBox]
    have hend : doubleBox (m + 1) = fun _ => L := by
      funext j; simp [doubleBox, j.2]
    have := hstep (m + 1) (le_refl _)
    rwa [h0, hend] at this

/-- Finite equivalence of `β_L(g)` and `Γ_L(g)` (`BE:Theorem 5` = `BE:thm:symmetriccube`):
for every `k ≥ 2`, there exist `0 < c_k ≤ C_k` depending only on `k` such that for all
commuting automorphisms `Ds`, bounded measurable `g`, and `L ≥ 1`,
`c_k * Γ_L(g) ≤ β_L(g) ≤ C_k * Γ_L(g)`. -/
theorem be_theorem_5_equiv {k : ℕ} (hk : 2 ≤ k) :
    ∃ c_k C_k : ℝ, 0 < c_k ∧ 0 < C_k ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (Ds : Fin k → X ≃ᵐ X) (_hD : CommutingAutomorphisms μ Ds)
        (g : X → ℂ) (_hg_meas : Measurable g) (_hg_bdd : ∀ x, ‖g x‖ ≤ 1)
        (L : ℕ) (_hL : 1 ≤ L),
        c_k * gammaBox μ Ds L g ≤ betaBox (Nat.le_trans (Nat.le_of_lt Nat.one_lt_two) hk) μ Ds L g ∧
        betaBox (Nat.le_trans (Nat.le_of_lt Nat.one_lt_two) hk) μ Ds L g ≤ C_k * gammaBox μ Ds L g := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let a_k : ℝ := (1 / 2 : ℝ) * ((8 * ((n + 2 : ℕ) : ℝ))⁻¹) ^ (n + 1)
  let e : ℝ := (1 : ℝ) / ((2 : ℝ) ^ (n + 2))
  have ha_pos : 0 < a_k := by
    dsimp only [a_k]
    positivity
  have he_nonneg : 0 ≤ e := by
    dsimp only [e]
    positivity
  refine ⟨a_k ^ e, 1, Real.rpow_pos_of_pos ha_pos e, zero_lt_one, ?_⟩
  intro X _ μ _ Ds hD g hg_meas hg_bdd L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hG_nonneg : 0 ≤ gammaBoxPow μ Ds L g :=
    gammaBoxPow_nonneg (by omega : 1 ≤ n + 2) Ds hD L g hg_meas hg_bdd
  -- Upper bound: `betaBoxPow ≤ gammaBoxPow`
  have hupper_pow : betaBoxPow (by omega : 1 ≤ n + 2) μ Ds L g ≤ gammaBoxPow μ Ds L g := by
    have hcons : (fun _ : Fin (n + 2) => L) = Fin.cons L (fun _ : Fin (n + 1) => L) := by
      funext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [betaBoxPow_eq_sum_J (by omega : 1 ≤ n + 2) Ds L hL g,
      ← rectGammaPow_eq_gammaBoxPow Ds hD L hL g hg_meas hg_bdd, hcons,
      rectGammaPow_cons_const_eq_sum_J Ds hD L L hL hL g hg_meas hg_bdd]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h' _ => ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (JTerm_nonneg Ds hD L hL g hg_meas hg_bdd h')
    rw [Finset.sum_div]
    exact max_zero_one_sub_sum_le_prod Finset.univ (fun j => |(h' j : ℝ)| / (L : ℝ))
      (fun j _ => div_nonneg (abs_nonneg _) (le_of_lt hL_pos))
  -- Lower bound: `a_k * gammaBoxPow ≤ betaBoxPow`
  have hlower_pow : a_k * gammaBoxPow μ Ds L g ≤ betaBoxPow (by omega : 1 ≤ n + 2) μ Ds L g := by
    set r : ℕ := if L < 2 * (n + 2) then 1 else L / (2 * (n + 2))
    have hr1 : 1 ≤ r := by
      dsimp only [r]
      split_ifs with hlt
      · exact le_refl 1
      · exact Nat.div_pos (by omega) (by omega)
    have hrL : r ≤ L := by
      dsimp only [r]
      split_ifs with hlt
      · exact hL
      · exact Nat.div_le_self L _
    have hL_le_4kr : L ≤ 4 * (n + 2) * r := by
      dsimp only [r]
      split_ifs with hlt
      · omega
      · set d := 2 * (n + 2)
        have hdm : d * (L / d) + L % d = L := Nat.div_add_mod L d
        have hmod : L % d < d := Nat.mod_lt L (by omega)
        have hq1 : 1 ≤ L / d := Nat.div_pos (by omega) (by omega)
        have hle : d ≤ d * (L / d) := Nat.le_mul_of_pos_right d hq1
        have h4 : 4 * (n + 2) * (L / d) = 2 * (d * (L / d)) := by dsimp only [d]; ring
        omega
    have hhalf : ∀ h' ∈ intCube (n + 1) r,
        (1 / 2 : ℝ) ≤ max 0 (1 - (∑ j : Fin (n + 1), |(h' j : ℝ)|) / (L : ℝ)) := by
      intro h' hh'
      rw [intCube, Fintype.mem_piFinset] at hh'
      by_cases hlt : L < 2 * (n + 2)
      · have hr_eq : r = 1 := by simp [r, hlt]
        have hzero : ∑ j : Fin (n + 1), |(h' j : ℝ)| = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj := hh' j
          rw [hr_eq, Finset.mem_Ioo] at hj
          have h0 : h' j = 0 := by omega
          simp [h0]
        rw [hzero, zero_div, sub_zero]
        norm_num
      · have hr_eq : r = L / (2 * (n + 2)) := by simp [r, hlt]
        have h2kr_le_L : 2 * (n + 2) * r ≤ L := by
          rw [hr_eq]
          exact Nat.mul_div_le L (2 * (n + 2))
        have hsum_le : ∑ j : Fin (n + 1), |(h' j : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) * (r : ℝ) := by
          calc ∑ j : Fin (n + 1), |(h' j : ℝ)|
              ≤ ∑ _j : Fin (n + 1), (r : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hj := hh' j
                rw [Finset.mem_Ioo] at hj
                rw [abs_le]
                exact ⟨by exact_mod_cast (le_of_lt hj.1), by exact_mod_cast (le_of_lt hj.2)⟩
            _ = ((n + 1 : ℕ) : ℝ) * (r : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2kr_real : 2 * ((n + 2 : ℕ) : ℝ) * (r : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast h2kr_le_L
        have hsum_half : ∑ j : Fin (n + 1), |(h' j : ℝ)| ≤ (L : ℝ) / 2 := by
          have : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
          have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          nlinarith
        have hdiv_half : (∑ j : Fin (n + 1), |(h' j : ℝ)|) / (L : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hL_pos]
          linarith
        exact le_trans (by linarith) (le_max_right 0 _)
    have hsub : intCube (n + 1) r ⊆ intCube (n + 1) L := by
      intro h' hh'
      rw [intCube, Fintype.mem_piFinset] at hh' ⊢
      intro j
      have hj := hh' j
      rw [Finset.mem_Ioo] at hj ⊢
      omega
    -- Step 1: Compare `betaBoxPow` to mixed rectangular box `(L, r, ..., r)`
    have hbeta_ge_mix :
        (1 / 2 : ℝ) * ((r : ℝ) / (L : ℝ)) ^ (n + 1) *
          rectGammaPow μ Ds (Fin.cons L (fun _ : Fin (n + 1) => r)) g ≤
        betaBoxPow (by omega : 1 ≤ n + 2) μ Ds L g := by
      rw [betaBoxPow_eq_sum_J (by omega : 1 ≤ n + 2) Ds L hL g,
        rectGammaPow_cons_const_eq_sum_J Ds hD L r hL hr1 g hg_meas hg_bdd]
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcoef : (1 / 2 : ℝ) * ((r : ℝ) / (L : ℝ)) ^ (n + 1) * (((r : ℝ) ^ (n + 1))⁻¹) =
          ((L : ℝ) ^ (n + 1))⁻¹ * (1 / 2 : ℝ) := by
        have hrp : (r : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hr_ne
        rw [div_pow, div_eq_mul_inv]
        calc (1 / 2 : ℝ) * ((r : ℝ) ^ (n + 1) * ((L : ℝ) ^ (n + 1))⁻¹) * ((r : ℝ) ^ (n + 1))⁻¹
            = ((r : ℝ) ^ (n + 1) * ((r : ℝ) ^ (n + 1))⁻¹) * (((L : ℝ) ^ (n + 1))⁻¹ * (1 / 2 : ℝ)) := by ring
          _ = ((L : ℝ) ^ (n + 1))⁻¹ * (1 / 2 : ℝ) := by rw [mul_inv_cancel₀ hrp, one_mul]
      rw [← mul_assoc, hcoef, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      calc ∑ h' ∈ intCube (n + 1) r,
            (1 / 2 : ℝ) * ((∏ j : Fin (n + 1), triWeight r (h' j)) * JTerm μ Ds L g h')
          ≤ ∑ h' ∈ intCube (n + 1) r,
            max 0 (1 - (∑ j : Fin (n + 1), |(h' j : ℝ)|) / (L : ℝ)) * JTerm μ Ds L g h' := by
            refine Finset.sum_le_sum fun h' hh' => ?_
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (JTerm_nonneg Ds hD L hL g hg_meas hg_bdd h')
            have hprod_le : (∏ j : Fin (n + 1), triWeight r (h' j)) ≤ 1 :=
              prod_le_one_real Finset.univ (fun j _ => triWeight_nonneg r (h' j))
                (fun j _ => triWeight_le_one r (h' j))
            have h12 : (1 / 2 : ℝ) * (∏ j : Fin (n + 1), triWeight r (h' j)) ≤ 1 / 2 := by
              linarith
            exact h12.trans (hhalf h' hh')
        _ ≤ ∑ h' ∈ intCube (n + 1) L,
            max 0 (1 - (∑ j : Fin (n + 1), |(h' j : ℝ)|) / (L : ℝ)) * JTerm μ Ds L g h' := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun h' _ _ => ?_
            exact mul_nonneg (le_max_left 0 _) (JTerm_nonneg Ds hD L hL g hg_meas hg_bdd h')
    -- Step 2: Compare `gammaBoxPow L` to mixed rectangular box `(L, r, ..., r)`
    have hgamma_le_mix :
        gammaBoxPow μ Ds L g ≤
          (2 : ℝ) ^ (n + 1) * rectGammaPow μ Ds (Fin.cons L (fun _ : Fin (n + 1) => r)) g := by
      rw [← rectGammaPow_eq_gammaBoxPow Ds hD L hL g hg_meas hg_bdd]
      let mixBox : ℕ → Fin (n + 2) → ℕ :=
        fun s j => if j.1 = 0 then L else if j.1 ≤ s then r else L
      have hind : ∀ s : ℕ, s ≤ n + 1 →
          rectGammaPow μ Ds (mixBox 0) g ≤ (2 : ℝ) ^ s * rectGammaPow μ Ds (mixBox s) g := by
        intro s hs
        induction s with
        | zero => simp
        | succ s ih =>
          have hprev := ih (by omega)
          let i0 : Fin (n + 2) := ⟨s + 1, by omega⟩
          have hM : ∀ j, 1 ≤ mixBox s j := by
            intro j; dsimp only [mixBox]; split_ifs <;> omega
          have heq1 : mixBox s = Function.update (mixBox s) i0 L := by
            funext j
            by_cases hj : j = i0
            · subst hj; simp [mixBox, i0]
            · simp [Function.update_of_ne hj]
          have heq2 : mixBox (s + 1) = Function.update (mixBox s) i0 r := by
            funext j
            by_cases hj : j = i0
            · subst hj; simp [mixBox, i0]
            · have hne : j.1 ≠ s + 1 := fun h => hj (Fin.ext h)
              simp only [Function.update_of_ne hj, mixBox]
              have hiff : (j.1 ≤ s + 1) ↔ (j.1 ≤ s) := by omega
              simp [hiff]
          have hstep : rectGammaPow μ Ds (mixBox s) g ≤
              2 * rectGammaPow μ Ds (mixBox (s + 1)) g := by
            rw [heq1, heq2]
            exact rectGammaPow_le_two_mul_update Ds hD (mixBox s) hM i0 r L hr1 hrL
              g hg_meas hg_bdd
          calc rectGammaPow μ Ds (mixBox 0) g
              ≤ (2 : ℝ) ^ s * rectGammaPow μ Ds (mixBox s) g := hprev
            _ ≤ (2 : ℝ) ^ s * (2 * rectGammaPow μ Ds (mixBox (s + 1)) g) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = (2 : ℝ) ^ (s + 1) * rectGammaPow μ Ds (mixBox (s + 1)) g := by
                rw [pow_succ]; ring
      have h0 : mixBox 0 = fun _ => L := by
        funext j
        dsimp only [mixBox]
        by_cases hj : j.1 = 0
        · simp [hj]
        · have hnot : ¬ j.1 ≤ 0 := by omega
          simp [hj, hnot]
      have hend : mixBox (n + 1) = Fin.cons L (fun _ : Fin (n + 1) => r) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [mixBox]
        · intro i
          have hle : i.1 + 1 ≤ n + 1 := by omega
          simp [mixBox, hle]
      have := hind (n + 1) (le_refl _)
      rwa [h0, hend] at this
    -- Step 3: Combine Step 1 and Step 2
    have hratio : (4 * ((n + 2 : ℕ) : ℝ))⁻¹ ≤ (r : ℝ) / (L : ℝ) := by
      have h4k_pos : (0 : ℝ) < 4 * ((n + 2 : ℕ) : ℝ) := by positivity
      rw [inv_eq_one_div, div_le_div_iff₀ h4k_pos hL_pos, one_mul]
      have hreal : (L : ℝ) ≤ 4 * ((n + 2 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hL_le_4kr
      rw [mul_comm]
      exact hreal
    have hratio_pow : ((4 * ((n + 2 : ℕ) : ℝ))⁻¹) ^ (n + 1) ≤ ((r : ℝ) / (L : ℝ)) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hratio (n + 1)
    have hmix_nonneg : 0 ≤ rectGammaPow μ Ds (Fin.cons L (fun _ : Fin (n + 1) => r)) g :=
      rectGammaPow_nonneg Ds _ g
    have h8eq : ((8 * ((n + 2 : ℕ) : ℝ))⁻¹) ^ (n + 1) =
        ((4 * ((n + 2 : ℕ) : ℝ))⁻¹) ^ (n + 1) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [← inv_pow, ← mul_pow, ← mul_inv]
      congr 2
      ring
    calc a_k * gammaBoxPow μ Ds L g
        = (1 / 2 : ℝ) * ((4 * ((n + 2 : ℕ) : ℝ))⁻¹) ^ (n + 1) *
            (((2 : ℝ) ^ (n + 1))⁻¹ * gammaBoxPow μ Ds L g) := by
          dsimp only [a_k]; rw [h8eq]; ring
      _ ≤ (1 / 2 : ℝ) * ((4 * ((n + 2 : ℕ) : ℝ))⁻¹) ^ (n + 1) *
            rectGammaPow μ Ds (Fin.cons L (fun _ : Fin (n + 1) => r)) g := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_mul_le_iff₀ (by positivity)]
          exact hgamma_le_mix
      _ ≤ (1 / 2 : ℝ) * ((r : ℝ) / (L : ℝ)) ^ (n + 1) *
            rectGammaPow μ Ds (Fin.cons L (fun _ : Fin (n + 1) => r)) g := by
          refine mul_le_mul_of_nonneg_right ?_ hmix_nonneg
          exact mul_le_mul_of_nonneg_left hratio_pow (by positivity)
      _ ≤ betaBoxPow (by omega : 1 ≤ n + 2) μ Ds L g := hbeta_ge_mix
  -- Conclude on `2^k`-th roots
  have hB_nonneg : 0 ≤ betaBoxPow (by omega : 1 ≤ n + 2) μ Ds L g :=
    le_trans (mul_nonneg (le_of_lt ha_pos) hG_nonneg) hlower_pow
  constructor
  · unfold gammaBox betaBox
    rw [max_eq_right hG_nonneg, max_eq_right hB_nonneg]
    dsimp only [e]
    rw [← Real.mul_rpow (le_of_lt ha_pos) hG_nonneg]
    exact Real.rpow_le_rpow (mul_nonneg (le_of_lt ha_pos) hG_nonneg) hlower_pow he_nonneg
  · unfold gammaBox betaBox
    rw [max_eq_right hG_nonneg, max_eq_right hB_nonneg, one_mul]
    exact Real.rpow_le_rpow hB_nonneg hupper_pow he_nonneg

end

end JumpsMultipleErgodic.BoxSymmetric
