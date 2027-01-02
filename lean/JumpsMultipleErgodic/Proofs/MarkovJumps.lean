-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import JumpsMultipleErgodic.Defs.Markov
public import JumpsMultipleErgodic.Proofs.MarkovReversible
public import JumpsMultipleErgodic.Proofs.MarkovForm

@[expose] public section

/-!
# Section 11.7 (`CT:Theorem 7` = `CT:thm:stepjumps`) and Intro Theorem 5 (`thm:intromarkov`)

Proves directly from first principles (no Bourgain jump axiom!):
- Equivalence `J_2(v) ≤ 𝓙_N(v) ≤ 2 J_2(v)` between the jump seminorm `J_2` and the dual
  convex seminorm `𝓙_N(v) = sup_I (E ∑_{(a,b] ∈ I} |v_b - v_a|) / (E |I|)^{1/2}`.
- Subadditivity and conditional-Jensen contraction `𝓙_N(J^* Z) ≤ 𝓙_N(Z)` under `J^*`.
- Direct stopping-time + orthogonality proof of `J_2(E_n Z : 0 ≤ n ≤ N) ≤ 2 ‖Z‖_2` for
  any finite reverse `L^2` martingale `(E_n Z)_{n=0}^N`.
- `CT:Theorem 7` jump bounds for reversible steps (`16 / δ`) and form-bounded steps (`16 C^2`).
- Headline Intro Theorem 5 (`thm:intromarkov`).
-/

namespace JumpsMultipleErgodic.MarkovJumps

open MeasureTheory ProbabilityTheory Finset Filter Topology
  JumpsMultipleErgodic.Markov JumpsMultipleErgodic.MarkovReversible JumpsMultipleErgodic.MarkovForm
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-- A measurable family of disjoint index intervals `{(a, b]}` inside `{0, ..., N}` chosen at each
point `x : X`, represented by a measurable map assigning each `x` a finite list of disjoint pairs
`a < b ≤ N` (as a `Finset (ℕ × ℕ)` of pairwise disjoint ordered pairs). -/
structure MeasIntervalFamily (X : Type*) [MeasurableSpace X] (N : ℕ) where
  pairs : X → Finset (ℕ × ℕ)
  meas : ∀ p : ℕ × ℕ, MeasurableSet {x : X | p ∈ pairs x}
  valid : ∀ x p, p ∈ pairs x → p.1 < p.2 ∧ p.2 ≤ N
  disjoint : ∀ x p q, p ∈ pairs x → q ∈ pairs x → p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1

/-- The convex dual jump seminorm `𝓙_N(v)` on `{0, ..., N}` from `CT:Theorem 7` (`L7380-L7385`):
`sup_I (∫ x, ∑_{(a,b] ∈ I(x)} ‖v b x - v a x‖ ∂ν) / (∫ x, |I(x)| ∂ν)^(1/2)`. -/
def jumpDualSeminorm {X : Type*} [MeasurableSpace X] (ν : Measure X) (N : ℕ)
    (v : ℕ → X → ℂ) : ℝ≥0∞ :=
  ⨆ (I : MeasIntervalFamily X N)
    (_ : 0 < ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν),
    (∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν) /
      (∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν) ^ (1 / 2 : ℝ)

/-! ### Private combinatorial and measure-theoretic helpers -/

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

private def allPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => p.1 < p.2)

private lemma mem_allPairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ allPairs N ↔ p.1 < p.2 ∧ p.2 ≤ N := by
  simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private def validFamilies (N : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (allPairs N).powerset.filter (fun s =>
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1)

private lemma mem_validFamilies {N : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ validFamilies N ↔
      (∀ p ∈ s, p.1 < p.2 ∧ p.2 ≤ N) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1) := by
  simp only [validFamilies, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    mem_allPairs]

private lemma empty_mem_validFamilies (N : ℕ) : (∅ : Finset (ℕ × ℕ)) ∈ validFamilies N := by
  rw [mem_validFamilies]
  simp

private lemma card_le_of_valid {N : ℕ} {s : Finset (ℕ × ℕ)}
    (hval : ∀ p ∈ s, p.1 < p.2 ∧ p.2 ≤ N)
    (hdisj : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1) :
    s.card ≤ N := by
  have hinj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    rcases hdisj p hp q hq hne with h | h
    · have := (hval q hq).1; omega
    · have := (hval p hp).1; omega
  have hsub : s.image Prod.snd ⊆ Finset.Icc 1 N := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have := hval p hp
    simp only [Finset.mem_Icc]
    omega
  calc s.card = (s.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

private lemma chain_right_le_left {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    {S : Set ℕ} {ε : ℝ} {m : ℕ} (c : JumpChain u S ε m) :
    ∀ {i j : Fin m}, i < j → c.right i ≤ c.left j := by
  have h : ∀ (b : ℕ) (hb : b < m) (a : ℕ) (ha : a < m), a < b →
      c.right ⟨a, ha⟩ ≤ c.left ⟨b, hb⟩ := by
    intro b
    induction b with
    | zero => intro _ _ _ hab; omega
    | succ b ih =>
      intro hb a ha hab
      by_cases hEq : a = b
      · subst hEq
        exact c.ordered ⟨a, ha⟩ hb
      · have h1 : c.right ⟨a, ha⟩ ≤ c.left ⟨b, by omega⟩ := ih (by omega) a ha (by omega)
        have h2 : c.left ⟨b, by omega⟩ < c.right ⟨b, by omega⟩ := c.lt_pair ⟨b, by omega⟩
        have h3 : c.right ⟨b, by omega⟩ ≤ c.left ⟨b + 1, hb⟩ := c.ordered ⟨b, by omega⟩ hb
        omega
  intro i j hij
  exact h j.1 j.2 i.1 i.2 hij

private lemma validFamily_of_chain {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    {N m : ℕ} {lam : ℝ} (c : JumpChain u (Set.Iic N) lam m) :
    ∃ s ∈ validFamilies N, s.card = m ∧ ∀ p ∈ s, lam < ‖u p.2 - u p.1‖ := by
  let f : Fin m → ℕ × ℕ := fun j => (c.left j, c.right j)
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h1 := c.lt_pair i
      have h2 := chain_right_le_left c hij
      have h3 : c.left i = c.left j := congr_arg Prod.fst heq
      omega
    · have h1 := c.lt_pair j
      have h2 := chain_right_le_left c hji
      have h3 : c.left i = c.left j := congr_arg Prod.fst heq
      omega
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [mem_validFamilies]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact ⟨c.lt_pair j, c.right_mem j⟩
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hpq (by rw [h])
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl (chain_right_le_left c h)
      · exact Or.inr (chain_right_le_left c h)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    exact c.large j

private lemma nonempty_chain_of_validFamily {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    {N : ℕ} {lam : ℝ} {s : Finset (ℕ × ℕ)}
    (hval : ∀ p ∈ s, p.1 < p.2 ∧ p.2 ≤ N)
    (hdisj : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1)
    (hlarge : ∀ p ∈ s, lam < ‖u p.2 - u p.1‖) :
    Nonempty (JumpChain u (Set.Iic N) lam s.card) := by
  have hinj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    rcases hdisj p hp q hq hne with h | h
    · have := (hval p hp).1; omega
    · have := (hval q hq).1; omega
  have hcard : (s.image Prod.fst).card = s.card := Finset.card_image_of_injOn hinj
  let e : Fin s.card ↪o ℕ := (s.image Prod.fst).orderEmbOfFin hcard
  have hex : ∀ j : Fin s.card, ∃ p ∈ s, p.1 = e j := fun j =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem (s.image Prod.fst) hcard j)
  let pair : Fin s.card → ℕ × ℕ := fun j => Classical.choose (hex j)
  have hpair_mem : ∀ j, pair j ∈ s := fun j => (Classical.choose_spec (hex j)).1
  have hpair_fst : ∀ j, (pair j).1 = e j := fun j => (Classical.choose_spec (hex j)).2
  exact ⟨{
    left := fun j => (pair j).1
    right := fun j => (pair j).2
    left_mem := fun j => by
      have := hval (pair j) (hpair_mem j)
      change (pair j).1 ≤ N
      omega
    right_mem := fun j => (hval (pair j) (hpair_mem j)).2
    lt_pair := fun j => (hval (pair j) (hpair_mem j)).1
    ordered := fun j hj => by
      let j' : Fin s.card := ⟨j.1 + 1, hj⟩
      have hlt : e j < e j' := e.strictMono (show j < j' by change j.1 < j.1 + 1; omega)
      have hfst_lt : (pair j).1 < (pair j').1 := by rwa [hpair_fst j, hpair_fst j']
      have hne : pair j ≠ pair j' := fun heq => by
        rw [heq] at hfst_lt
        exact lt_irrefl _ hfst_lt
      rcases hdisj (pair j) (hpair_mem j) (pair j') (hpair_mem j') hne with h | h
      · exact h
      · have := (hval (pair j') (hpair_mem j')).1; omega
    large := fun j => hlarge (pair j) (hpair_mem j)
  }⟩

open Classical in
private def pickBest (u : ℕ → ℂ) (lam : ℝ) : List (Finset (ℕ × ℕ)) → Finset (ℕ × ℕ)
  | [] => ∅
  | s :: rest =>
    let bestRest := pickBest u lam rest
    if (∀ p ∈ s, lam < ‖u p.2 - u p.1‖) ∧ bestRest.card < s.card then s else bestRest

private lemma pickBest_mem_validFamilies {N : ℕ} (u : ℕ → ℂ) (lam : ℝ)
    (L : List (Finset (ℕ × ℕ))) (hL : ∀ s ∈ L, s ∈ validFamilies N) :
    pickBest u lam L ∈ validFamilies N := by
  induction L with
  | nil => exact empty_mem_validFamilies N
  | cons s rest ih =>
    simp only [pickBest]
    split_ifs
    · exact hL s (by simp)
    · exact ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))

private lemma pickBest_large (u : ℕ → ℂ) (lam : ℝ) (L : List (Finset (ℕ × ℕ))) :
    ∀ p ∈ pickBest u lam L, lam < ‖u p.2 - u p.1‖ := by
  induction L with
  | nil => simp [pickBest]
  | cons s rest ih =>
    simp only [pickBest]
    split_ifs with h
    · exact h.1
    · exact ih

private lemma pickBest_maximal (u : ℕ → ℂ) (lam : ℝ) (L : List (Finset (ℕ × ℕ))) :
    ∀ s ∈ L, (∀ p ∈ s, lam < ‖u p.2 - u p.1‖) → s.card ≤ (pickBest u lam L).card := by
  induction L with
  | nil => intro s hs; simp at hs
  | cons s₀ rest ih =>
    intro s hs hlarge
    simp only [pickBest]
    rcases List.mem_cons.mp hs with rfl | hmem
    · split_ifs with h
      · exact le_rfl
      · push_neg at h
        exact h hlarge
    · have hle := ih s hmem hlarge
      split_ifs with h
      · omega
      · exact hle

private lemma pickBest_measurableSet_eq {X : Type*} [MeasurableSpace X] {N : ℕ}
    {v : ℕ → X → ℂ} (hv : ∀ n ≤ N, Measurable (v n)) (lam : ℝ)
    (L : List (Finset (ℕ × ℕ))) (hL : ∀ s ∈ L, s ∈ validFamilies N) :
    ∀ t : Finset (ℕ × ℕ), MeasurableSet {x : X | pickBest (fun n => v n x) lam L = t} := by
  induction L with
  | nil =>
    intro t
    simp only [pickBest]
    by_cases ht : (∅ : Finset (ℕ × ℕ)) = t
    · simp [ht]
    · simp [ht]
  | cons s rest ih =>
    have hs_mem : s ∈ validFamilies N := hL s (by simp)
    have hrest_mem : ∀ r ∈ rest, r ∈ validFamilies N := fun r hr =>
      hL r (List.mem_cons_of_mem _ hr)
    have ih' := ih hrest_mem
    have hA : MeasurableSet {x : X | ∀ p ∈ s, lam < ‖v p.2 x - v p.1 x‖} := by
      have heq : {x : X | ∀ p ∈ s, lam < ‖v p.2 x - v p.1 x‖} =
          ⋂ p ∈ s, {x : X | lam < ‖v p.2 x - v p.1 x‖} := by ext x; simp
      rw [heq]
      refine MeasurableSet.biInter s.countable_toSet fun p hp => ?_
      have hp_val := (mem_validFamilies.mp hs_mem).1 p hp
      exact measurableSet_lt measurable_const
        (((hv p.2 hp_val.2).sub (hv p.1 (by omega))).norm)
    have hB : MeasurableSet {x : X | (pickBest (fun n => v n x) lam rest).card < s.card} := by
      have heq : {x : X | (pickBest (fun n => v n x) lam rest).card < s.card} =
          ⋃ r ∈ (validFamilies N).filter (fun r => r.card < s.card),
            {x : X | pickBest (fun n => v n x) lam rest = r} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
        constructor
        · intro hlt
          exact ⟨pickBest (fun n => v n x) lam rest,
            ⟨pickBest_mem_validFamilies _ _ rest hrest_mem, hlt⟩, rfl⟩
        · rintro ⟨r, ⟨_, hlt⟩, hr⟩
          rw [hr]; exact hlt
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun r _ => ih' r
    intro t
    by_cases hts : s = t
    · subst hts
      have heq : {x : X | pickBest (fun n => v n x) lam (s :: rest) = s} =
          ({x : X | ∀ p ∈ s, lam < ‖v p.2 x - v p.1 x‖} ∩
            {x : X | (pickBest (fun n => v n x) lam rest).card < s.card}) ∪
          (({x : X | ∀ p ∈ s, lam < ‖v p.2 x - v p.1 x‖} ∩
            {x : X | (pickBest (fun n => v n x) lam rest).card < s.card})ᶜ ∩
            {x : X | pickBest (fun n => v n x) lam rest = s}) := by
        ext x
        simp only [pickBest, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff]
        by_cases hc : (∀ p ∈ s, lam < ‖v p.2 x - v p.1 x‖) ∧
            (pickBest (fun n => v n x) lam rest).card < s.card
        · rw [if_pos hc]
          exact iff_of_true rfl (Or.inl hc)
        · rw [if_neg hc]
          exact ⟨fun h => Or.inr ⟨hc, h⟩, fun h => h.elim (fun h1 => (hc h1).elim) (fun h2 => h2.2)⟩
      rw [heq]
      exact (hA.inter hB).union ((hA.inter hB).compl.inter (ih' s))
    · have heq : {x : X | pickBest (fun n => v n x) lam (s :: rest) = t} =
          ({x : X | ∀ p ∈ s, lam < ‖v p.2 x - v p.1 x‖} ∩
            {x : X | (pickBest (fun n => v n x) lam rest).card < s.card})ᶜ ∩
          {x : X | pickBest (fun n => v n x) lam rest = t} := by
        ext x
        simp only [pickBest, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hc : (∀ p ∈ s, lam < ‖v p.2 x - v p.1 x‖) ∧
            (pickBest (fun n => v n x) lam rest).card < s.card
        · rw [if_pos hc]
          exact iff_of_false hts (fun h => h.1 hc)
        · rw [if_neg hc]
          exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
      rw [heq]
      exact (hA.inter hB).compl.inter (ih' t)

private def optimalFamily {X : Type*} [MeasurableSpace X] {N : ℕ}
    {v : ℕ → X → ℂ} (hv : ∀ n ≤ N, Measurable (v n)) (lam : ℝ) :
    MeasIntervalFamily X N where
  pairs x := pickBest (fun n => v n x) lam (validFamilies N).toList
  meas p := by
    have hL : ∀ s ∈ (validFamilies N).toList, s ∈ validFamilies N := fun s hs =>
      Finset.mem_toList.mp hs
    have heq : {x : X | p ∈ pickBest (fun n => v n x) lam (validFamilies N).toList} =
        ⋃ t ∈ (validFamilies N).filter (fun t => p ∈ t),
          {x : X | pickBest (fun n => v n x) lam (validFamilies N).toList = t} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · intro hp
        exact ⟨pickBest (fun n => v n x) lam (validFamilies N).toList,
          ⟨pickBest_mem_validFamilies _ _ _ hL, hp⟩, rfl⟩
      · rintro ⟨t, ⟨_, hp⟩, ht⟩
        rw [ht]; exact hp
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun t _ =>
      pickBest_measurableSet_eq hv lam _ hL t
  valid x p hp := by
    have hL : ∀ s ∈ (validFamilies N).toList, s ∈ validFamilies N := fun s hs =>
      Finset.mem_toList.mp hs
    exact (mem_validFamilies.mp (pickBest_mem_validFamilies _ _ _ hL)).1 p hp
  disjoint x p q hp hq hpq := by
    have hL : ∀ s ∈ (validFamilies N).toList, s ∈ validFamilies N := fun s hs =>
      Finset.mem_toList.mp hs
    exact (mem_validFamilies.mp (pickBest_mem_validFamilies _ _ _ hL)).2 p hp q hq hpq

private lemma optimalFamily_card_eq_jumpCountOn {X : Type*} [MeasurableSpace X] {N : ℕ}
    {v : ℕ → X → ℂ} (hv : ∀ n ≤ N, Measurable (v n)) (lam : ℝ) (x : X) :
    jumpCountOn (fun n => v n x) (Set.Iic N) lam = (((optimalFamily hv lam).pairs x).card : ℕ∞) := by
  apply le_antisymm
  · refine iSup₂_le fun m ⟨c⟩ => ?_
    obtain ⟨s, hs_mem, hs_card, hs_large⟩ := validFamily_of_chain c
    have hle := pickBest_maximal (fun n => v n x) lam (validFamilies N).toList s
      (Finset.mem_toList.mpr hs_mem) hs_large
    rw [hs_card] at hle
    exact_mod_cast hle
  · have hlarge : ∀ p ∈ (optimalFamily hv lam).pairs x, lam < ‖v p.2 x - v p.1 x‖ :=
      pickBest_large (fun n => v n x) lam (validFamilies N).toList
    have hne := nonempty_chain_of_validFamily (u := fun n => v n x) (N := N) (lam := lam)
      ((optimalFamily hv lam).valid x)
      (fun p hp q hq => (optimalFamily hv lam).disjoint x p q hp hq) hlarge
    exact le_iSup₂_of_le ((optimalFamily hv lam).pairs x).card hne le_rfl

private lemma measurable_family_card {X : Type*} [MeasurableSpace X] {N : ℕ}
    (I : MeasIntervalFamily X N) :
    Measurable (fun x => ((I.pairs x).card : ℝ≥0∞)) := by
  have heq : (fun x => ((I.pairs x).card : ℝ≥0∞)) =
      fun x => ∑ p ∈ allPairs N, if p ∈ I.pairs x then (1 : ℝ≥0∞) else 0 := by
    ext x
    have hsub : I.pairs x ⊆ allPairs N := fun p hp => mem_allPairs.mpr (I.valid x p hp)
    have hfilt : (allPairs N).filter (fun p => p ∈ I.pairs x) = I.pairs x := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hp => hsub hp
    calc ((I.pairs x).card : ℝ≥0∞)
        = (((allPairs N).filter (fun p => p ∈ I.pairs x)).card : ℝ≥0∞) := by rw [hfilt]
      _ = ∑ p ∈ allPairs N, ((if p ∈ I.pairs x then 1 else 0 : ℕ) : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
      _ = ∑ p ∈ allPairs N, if p ∈ I.pairs x then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> simp
  rw [heq]
  exact Finset.measurable_sum _ fun p _ =>
    Measurable.ite (I.meas p) measurable_const measurable_const

private lemma lintegral_family_card_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {N : ℕ} (I : MeasIntervalFamily X N) :
    ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν ≤ (N : ℝ≥0∞) := by
  calc ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν
      ≤ ∫⁻ _x, (N : ℝ≥0∞) ∂ν := by
        refine lintegral_mono fun x => ?_
        exact_mod_cast card_le_of_valid (I.valid x) (fun p hp q hq => I.disjoint x p q hp hq)
    _ = (N : ℝ≥0∞) := by simp

private lemma lintegral_family_card_ne_top {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {N : ℕ} (I : MeasIntervalFamily X N) :
    ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (lintegral_family_card_le ν I)

private lemma ennreal_rpow_half_sq (a : ℝ≥0∞) :
    (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast (a ^ (1 / 2 : ℝ)) 2, ← ENNReal.rpow_mul]
  have h : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h, ENNReal.rpow_one]

private lemma ennreal_rpow_half_mul_self (a : ℝ≥0∞) :
    a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
  rw [← sq]
  exact ennreal_rpow_half_sq a

private lemma ennreal_sq_rpow_half (a : ℝ≥0∞) :
    (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast a 2, ← ENNReal.rpow_mul]
  have h : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [h, ENNReal.rpow_one]

private lemma ennreal_sum_tsum {α : Type*} (s : Finset α) (f : α → ℕ → ℝ≥0∞) :
    ∑ a ∈ s, ∑' m : ℕ, f a m = ∑' m : ℕ, ∑ a ∈ s, f a m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Summable.tsum_add ENNReal.summable ENNReal.summable]
    congr 1
    ext m
    rw [Finset.sum_insert ha]

private lemma ennreal_tsum_split (f : ℕ → ℝ≥0∞) (M : ℕ) :
    ∑' m : ℕ, f m = (∑ m ∈ Finset.range M, f m) + ∑' k : ℕ, f (k + M) := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let n : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range (M + n) := fun m hm =>
      Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hm; dsimp at this; omega)
    calc ∑ m ∈ s, f m
        ≤ ∑ m ∈ Finset.range (M + n), f m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le)
      _ = (∑ m ∈ Finset.range M, f m) + ∑ k ∈ Finset.range n, f (M + k) :=
          Finset.sum_range_add f M n
      _ = (∑ m ∈ Finset.range M, f m) + ∑ k ∈ Finset.range n, f (k + M) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => by rw [add_comm]
      _ ≤ (∑ m ∈ Finset.range M, f m) + ∑' k : ℕ, f (k + M) := by
          gcongr
          exact ENNReal.sum_le_tsum (Finset.range n)
  · have hfg : ∀ m : ℕ, f m = (if m < M then f m else 0) + (if M ≤ m then f m else 0) := by
      intro m
      split_ifs <;> first | omega | simp
    rw [show (∑' m : ℕ, f m) =
        ∑' m : ℕ, ((if m < M then f m else 0) + (if M ≤ m then f m else 0)) from tsum_congr hfg]
    rw [Summable.tsum_add ENNReal.summable ENNReal.summable]
    refine add_le_add ?_ ?_
    · calc ∑ m ∈ Finset.range M, f m
          = ∑ m ∈ Finset.range M, (if m < M then f m else 0) :=
            Finset.sum_congr rfl fun m hm => by rw [if_pos (Finset.mem_range.mp hm)]
        _ ≤ ∑' m : ℕ, (if m < M then f m else 0) := ENNReal.sum_le_tsum (Finset.range M)
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      calc ∑ k ∈ s, f (k + M)
          = ∑ m ∈ s.image (· + M), (if M ≤ m then f m else 0) := by
            rw [Finset.sum_image (fun a _ b _ hab => by omega)]
            refine Finset.sum_congr rfl fun k _ => by rw [if_pos (Nat.le_add_left M k)]
        _ ≤ ∑' m : ℕ, (if M ≤ m then f m else 0) := ENNReal.sum_le_tsum _

private lemma ofReal_le_riemann_tsum {y h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal y ≤
      ENNReal.ofReal h * (1 + ∑' m : ℕ, if ((m + 1 : ℕ) : ℝ) * h < y then (1 : ℝ≥0∞) else 0) := by
  by_cases hyh : y ≤ h
  · calc ENNReal.ofReal y ≤ ENNReal.ofReal h := ENNReal.ofReal_le_ofReal hyh
      _ = ENNReal.ofReal h * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal h * (1 + ∑' m : ℕ, if ((m + 1 : ℕ) : ℝ) * h < y then (1 : ℝ≥0∞) else 0) := by
        gcongr
        exact le_self_add
  · push_neg at hyh
    let c : ℕ := Nat.ceil (y / h)
    have hc1 : 1 < c := by
      have : (1 : ℝ) < y / h := (one_lt_div hh).mpr hyh
      exact_mod_cast lt_of_lt_of_le this (Nat.le_ceil (y / h))
    let k : ℕ := c - 1
    have hk_succ : k + 1 = c := by omega
    have hy_le : y ≤ ((k + 1 : ℕ) : ℝ) * h := by
      rw [hk_succ]
      exact (div_le_iff₀ hh).mp (Nat.le_ceil (y / h))
    have hk_lt : (k : ℝ) * h < y := by
      have hkc : k < c := by omega
      have hlt : (k : ℝ) < y / h := Nat.lt_ceil.mp hkc
      exact (lt_div_iff₀ hh).mp hlt
    have hk_sum : (k : ℝ≥0∞) ≤
        ∑' m : ℕ, if ((m + 1 : ℕ) : ℝ) * h < y then (1 : ℝ≥0∞) else 0 := by
      calc (k : ℝ≥0∞) = ∑ _m ∈ Finset.range k, (1 : ℝ≥0∞) := by simp
        _ = ∑ m ∈ Finset.range k, if ((m + 1 : ℕ) : ℝ) * h < y then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : m + 1 ≤ k := by
            have := Finset.mem_range.mp hm
            omega
          have hmh : ((m + 1 : ℕ) : ℝ) * h < y := by
            have hle : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm1
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hh.le) hk_lt
          rw [if_pos hmh]
        _ ≤ ∑' m : ℕ, if ((m + 1 : ℕ) : ℝ) * h < y then (1 : ℝ≥0∞) else 0 :=
          ENNReal.sum_le_tsum (Finset.range k)
    calc ENNReal.ofReal y
        ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * h) := ENNReal.ofReal_le_ofReal hy_le
      _ = ENNReal.ofReal h * (1 + (k : ℝ≥0∞)) := by
          rw [mul_comm, ENNReal.ofReal_mul hh.le, ENNReal.ofReal_natCast, Nat.cast_add,
            Nat.cast_one, add_comm]
      _ ≤ ENNReal.ofReal h * (1 + ∑' m : ℕ, if ((m + 1 : ℕ) : ℝ) * h < y then (1 : ℝ≥0∞) else 0) := by
          gcongr

/-- First equivalence inequality (`L7387-L7389`): `J_2(v; [0, N]) ≤ 𝓙_N(v)`. -/
theorem jumpSeminorm2_le_dual {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (N : ℕ) (v : ℕ → X → ℂ)
    (hv : ∀ n ≤ N, Measurable (v n)) :
    jumpSeminorm2On ν v (Set.Iic N) ≤ jumpDualSeminorm ν N v := by
  refine iSup₂_le fun lam hlam => ?_
  let I : MeasIntervalFamily X N := optimalFamily hv lam
  have hcount : ∀ x : X,
      ((jumpCountOn (fun n => v n x) (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) = ((I.pairs x).card : ℝ≥0∞) := by
    intro x
    rw [optimalFamily_card_eq_jumpCountOn hv lam x]
    simp [I]
  simp_rw [hcount]
  set E_I : ℝ≥0∞ := ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν
  by_cases hE0 : E_I = 0
  · rw [hE0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero]
    exact zero_le
  · have hE_pos : 0 < E_I := pos_iff_ne_zero.mpr hE0
    have hE_top : E_I ≠ ⊤ := lintegral_family_card_ne_top ν I
    have hE_half_pos : 0 < E_I ^ (1 / 2 : ℝ) := ENNReal.rpow_pos hE_pos hE_top
    have hE_half_top : E_I ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE_top
    have hnum : ENNReal.ofReal lam * E_I ≤
        ∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν := by
      calc ENNReal.ofReal lam * E_I
          = ∫⁻ x, ENNReal.ofReal lam * ((I.pairs x).card : ℝ≥0∞) ∂ν := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν := by
            refine lintegral_mono fun x => ?_
            have hsum : ENNReal.ofReal lam * ((I.pairs x).card : ℝ≥0∞) =
                ∑ _p ∈ I.pairs x, ENNReal.ofReal lam := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hsum]
            refine Finset.sum_le_sum fun p hp => ENNReal.ofReal_le_ofReal ?_
            exact le_of_lt (pickBest_large (fun n => v n x) lam (validFamilies N).toList p hp)
    have hdiv : ENNReal.ofReal lam * E_I ^ (1 / 2 : ℝ) ≤
        (∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν) / E_I ^ (1 / 2 : ℝ) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hE_half_pos.ne') (Or.inl hE_half_top)]
      rw [mul_assoc, ennreal_rpow_half_mul_self E_I]
      exact hnum
    exact hdiv.trans (le_iSup₂_of_le I hE_pos le_rfl)

/-- Second equivalence inequality (`L7390-L7395`): `𝓙_N(v) ≤ 2 * J_2(v; [0, N])`,
via `∫_0^∞ min(E |I|, J_2^2 / t^2) dt = 2 J_2 (E |I|)^{1/2}`. -/
theorem dual_le_two_jumpSeminorm2 {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (N : ℕ) (v : ℕ → X → ℂ)
    (hv : ∀ n ≤ N, Measurable (v n)) :
    jumpDualSeminorm ν N v ≤ 2 * jumpSeminorm2On ν v (Set.Iic N) := by
  classical
  set J : ℝ≥0∞ := jumpSeminorm2On ν v (Set.Iic N)
  refine iSup₂_le fun I hE_pos => ?_
  set E_I : ℝ≥0∞ := ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν
  have hE_top : E_I ≠ ⊤ := lintegral_family_card_ne_top ν I
  have hE_half_pos : 0 < E_I ^ (1 / 2 : ℝ) := ENNReal.rpow_pos hE_pos hE_top
  have hE_half_top : E_I ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE_top
  rw [ENNReal.div_le_iff_le_mul (Or.inl hE_half_pos.ne') (Or.inl hE_half_top)]
  by_cases hJ_top : J = ⊤
  · rw [hJ_top]
    have h2top : (2 : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.mul_top (by norm_num)
    rw [h2top, ENNReal.top_mul hE_half_pos.ne']
    exact le_top
  let countAbove : ℝ → X → ℝ≥0∞ := fun t x =>
    (((I.pairs x).filter (fun p => t < ‖v p.2 x - v p.1 x‖)).card : ℝ≥0∞)
  have hcount_meas : ∀ t : ℝ, Measurable (countAbove t) := by
    intro t
    have heq : countAbove t = fun x =>
        ∑ p ∈ allPairs N, if p ∈ I.pairs x ∧ t < ‖v p.2 x - v p.1 x‖ then (1 : ℝ≥0∞) else 0 := by
      ext x
      have hsub : I.pairs x ⊆ allPairs N := fun p hp => mem_allPairs.mpr (I.valid x p hp)
      have hfilt : (allPairs N).filter (fun p => p ∈ I.pairs x ∧ t < ‖v p.2 x - v p.1 x‖) =
          (I.pairs x).filter (fun p => t < ‖v p.2 x - v p.1 x‖) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, hp1, hp2⟩; exact ⟨hp1, hp2⟩
        · rintro ⟨hp1, hp2⟩; exact ⟨hsub hp1, hp1, hp2⟩
      change (((I.pairs x).filter (fun p => t < ‖v p.2 x - v p.1 x‖)).card : ℝ≥0∞) = _
      rw [← hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [heq]
    refine Finset.measurable_sum _ fun p hp => ?_
    have hp_val := mem_allPairs.mp hp
    have hset : MeasurableSet {x : X | p ∈ I.pairs x ∧ t < ‖v p.2 x - v p.1 x‖} :=
      (I.meas p).inter
        (measurableSet_lt measurable_const (((hv p.2 hp_val.2).sub (hv p.1 (by omega))).norm))
    exact Measurable.ite hset measurable_const measurable_const
  have hcount_le_E : ∀ t : ℝ, ∫⁻ x, countAbove t x ∂ν ≤ E_I := fun t =>
    lintegral_mono fun x => by
      dsimp only [countAbove]
      exact_mod_cast Finset.card_filter_le (I.pairs x) _
  have hcount_le_J : ∀ t : ℝ, 0 < t →
      ∫⁻ x, countAbove t x ∂ν ≤ J ^ 2 / (ENNReal.ofReal t) ^ 2 := by
    intro t ht
    have hpt : ∀ x : X, countAbove t x ≤
        ((jumpCountOn (fun n => v n x) (Set.Iic N) t : ℕ∞) : ℝ≥0∞) := by
      intro x
      let s := (I.pairs x).filter (fun p => t < ‖v p.2 x - v p.1 x‖)
      have hs_sub : s ⊆ I.pairs x := Finset.filter_subset _ _
      have hne := nonempty_chain_of_validFamily
        (u := fun n => v n x) (N := N) (lam := t) (s := s)
        (fun p hp => I.valid x p (hs_sub hp))
        (fun p hp q hq hpq => I.disjoint x p q (hs_sub hp) (hs_sub hq) hpq)
        (fun p hp => (Finset.mem_filter.mp hp).2)
      have hle : (s.card : ℕ∞) ≤ jumpCountOn (fun n => v n x) (Set.Iic N) t :=
        le_iSup₂_of_le s.card hne le_rfl
      have hle' := enat_cast_mono hle
      simpa [countAbove, s] using hle'
    have hint_le : ∫⁻ x, countAbove t x ∂ν ≤
        ∫⁻ x, ((jumpCountOn (fun n => v n x) (Set.Iic N) t : ℕ∞) : ℝ≥0∞) ∂ν :=
      lintegral_mono hpt
    have hJ_bound : ENNReal.ofReal t * (∫⁻ x, countAbove t x ∂ν) ^ (1 / 2 : ℝ) ≤ J := by
      calc ENNReal.ofReal t * (∫⁻ x, countAbove t x ∂ν) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal t *
              (∫⁻ x, ((jumpCountOn (fun n => v n x) (Set.Iic N) t : ℕ∞) : ℝ≥0∞) ∂ν) ^ (1 / 2 : ℝ) := by
            gcongr
        _ ≤ J := le_iSup₂_of_le t ht le_rfl
    have hsq_le : (ENNReal.ofReal t) ^ 2 * (∫⁻ x, countAbove t x ∂ν) ≤ J ^ 2 := by
      have h1 : (ENNReal.ofReal t * (∫⁻ x, countAbove t x ∂ν) ^ (1 / 2 : ℝ)) ^ 2 ≤ J ^ 2 :=
        pow_le_pow_left' hJ_bound 2
      rw [mul_pow, ennreal_rpow_half_sq] at h1
      exact h1
    have ht0 : (ENNReal.ofReal t) ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.mpr ht).ne'
    have htt : (ENNReal.ofReal t) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htt), mul_comm]
    exact hsq_le
  have hriemann : ∀ h : ℝ, 0 < h →
      ∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν ≤
        ENNReal.ofReal h *
          (E_I + ∑' m : ℕ, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν) := by
    intro h hh
    have hpt : ∀ x : X,
        ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ≤
          ENNReal.ofReal h *
            (((I.pairs x).card : ℝ≥0∞) + ∑' m : ℕ, countAbove (((m + 1 : ℕ) : ℝ) * h) x) := by
      intro x
      calc ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖
          ≤ ∑ p ∈ I.pairs x,
              ENNReal.ofReal h *
                (1 + ∑' m : ℕ, if ((m + 1 : ℕ) : ℝ) * h < ‖v p.2 x - v p.1 x‖ then (1 : ℝ≥0∞) else 0) :=
            Finset.sum_le_sum fun p _ => ofReal_le_riemann_tsum hh
        _ = ENNReal.ofReal h *
              ∑ p ∈ I.pairs x,
                (1 + ∑' m : ℕ, if ((m + 1 : ℕ) : ℝ) * h < ‖v p.2 x - v p.1 x‖ then (1 : ℝ≥0∞) else 0) := by
            rw [Finset.mul_sum]
        _ = ENNReal.ofReal h *
              (((I.pairs x).card : ℝ≥0∞) + ∑' m : ℕ, countAbove (((m + 1 : ℕ) : ℝ) * h) x) := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ennreal_sum_tsum]
            congr 1
            refine tsum_congr fun m => ?_
            simp only [countAbove, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> simp
    calc ∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal h *
            (((I.pairs x).card : ℝ≥0∞) + ∑' m : ℕ, countAbove (((m + 1 : ℕ) : ℝ) * h) x) ∂ν :=
          lintegral_mono hpt
      _ = ENNReal.ofReal h *
            ∫⁻ x, (((I.pairs x).card : ℝ≥0∞) + ∑' m : ℕ, countAbove (((m + 1 : ℕ) : ℝ) * h) x) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal h *
            (E_I + ∫⁻ x, ∑' m : ℕ, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν) := by
          rw [lintegral_add_left (measurable_family_card I)]
      _ = ENNReal.ofReal h *
            (E_I + ∑' m : ℕ, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν) := by
          rw [lintegral_tsum (fun m => (hcount_meas _).aemeasurable)]
  by_cases hJ0 : J = 0
  · rw [hJ0, mul_zero, zero_mul]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    let h : ℝ := (ε : ℝ) / (E_I.toReal + 1)
    have hh : 0 < h := div_pos (NNReal.coe_pos.mpr hε) (by linarith [ENNReal.toReal_nonneg (a := E_I)])
    have htsum0 : ∑' m : ℕ, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν = 0 := by
      have hall : ∀ m : ℕ, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν = 0 := fun m => by
        have hm : 0 < ((m + 1 : ℕ) : ℝ) * h := by positivity
        have hle := hcount_le_J _ hm
        rw [hJ0] at hle
        simpa using hle
      simp_rw [hall, tsum_zero]
    calc ∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν
        ≤ ENNReal.ofReal h * (E_I + 0) := by
          have h1 := hriemann h hh
          rw [htsum0] at h1
          exact h1
      _ = ENNReal.ofReal (h * E_I.toReal) := by
          rw [add_zero, ENNReal.ofReal_mul hh.le, ENNReal.ofReal_toReal hE_top]
      _ ≤ ENNReal.ofReal (ε : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          have hden : 0 < E_I.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := E_I)]
          have hnum_le : (ε : ℝ) * E_I.toReal ≤ (ε : ℝ) * (E_I.toReal + 1) := by
            nlinarith [NNReal.coe_nonneg ε]
          calc h * E_I.toReal = ((ε : ℝ) * E_I.toReal) / (E_I.toReal + 1) := by simp [h]; ring
            _ ≤ ((ε : ℝ) * (E_I.toReal + 1)) / (E_I.toReal + 1) :=
                div_le_div_of_nonneg_right hnum_le hden.le
            _ = (ε : ℝ) := mul_div_cancel_right₀ (ε : ℝ) hden.ne'
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  · set j : ℝ := J.toReal
    set e : ℝ := E_I.toReal
    have hj : 0 < j := ENNReal.toReal_pos hJ0 hJ_top
    have he : 0 < e := ENNReal.toReal_pos hE_pos.ne' hE_top
    have hsqe : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
    have hJ_eq : J = ENNReal.ofReal j := (ENNReal.ofReal_toReal hJ_top).symm
    have hE_eq : E_I = ENNReal.ofReal e := (ENNReal.ofReal_toReal hE_top).symm
    have hE_half_eq : E_I ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt e) := by
      rw [hE_eq, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg he.le (by norm_num)]
    have hrhs_eq : 2 * J * E_I ^ (1 / 2 : ℝ) = ENNReal.ofReal (2 * j * Real.sqrt e) := by
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
        simp only [Nat.cast_ofNat]
      rw [h2eq, hJ_eq, hE_half_eq, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hrhs_eq]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    let M : ℕ := Nat.ceil (j * Real.sqrt e / (ε : ℝ)) + 1
    have hM1 : 1 ≤ M := Nat.le_add_left 1 _
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    let t0 : ℝ := j / Real.sqrt e
    have ht0 : 0 < t0 := div_pos hj hsqe
    let h : ℝ := t0 / (M : ℝ)
    have hh : 0 < h := div_pos ht0 hM_pos
    have hsplit : ∑' m : ℕ, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν =
        (∑ m ∈ Finset.range M, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν) +
        ∑' k : ℕ, ∫⁻ x, countAbove (((k + M + 1 : ℕ) : ℝ) * h) x ∂ν :=
      ennreal_tsum_split (fun m => ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν) M
    have hhead : ∑ m ∈ Finset.range M, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν ≤
        (M : ℝ≥0∞) * E_I := by
      calc ∑ m ∈ Finset.range M, ∫⁻ x, countAbove (((m + 1 : ℕ) : ℝ) * h) x ∂ν
          ≤ ∑ _m ∈ Finset.range M, E_I := Finset.sum_le_sum fun m _ => hcount_le_E _
        _ = (M : ℝ≥0∞) * E_I := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htail : ∑' k : ℕ, ∫⁻ x, countAbove (((k + M + 1 : ℕ) : ℝ) * h) x ∂ν ≤
        ENNReal.ofReal (j ^ 2 / h ^ 2) * ENNReal.ofReal (1 / (M : ℝ)) := by
      have hterm : ∀ k : ℕ, ∫⁻ x, countAbove (((k + M + 1 : ℕ) : ℝ) * h) x ∂ν ≤
          ENNReal.ofReal (j ^ 2 / h ^ 2) *
            ENNReal.ofReal (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) := by
        intro k
        have htk : 0 < ((k + M + 1 : ℕ) : ℝ) * h := by positivity
        have h1 := hcount_le_J (((k + M + 1 : ℕ) : ℝ) * h) htk
        have h2 : J ^ 2 / (ENNReal.ofReal (((k + M + 1 : ℕ) : ℝ) * h)) ^ 2 =
            ENNReal.ofReal (j ^ 2 / h ^ 2) *
              ENNReal.ofReal (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hJ_eq, ← ENNReal.ofReal_pow hj.le 2, ← ENNReal.ofReal_pow htk.le 2,
            ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos htk),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hne1 : ((k + M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : h ≠ 0 := hh.ne'
          field_simp
        rw [h2] at h1
        refine h1.trans ?_
        gcongr
        have ha : (0 : ℝ) < ((k + M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((k + M + 1 : ℕ) : ℝ) = ((k + M : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have heq_sub : 1 / ((k + M : ℕ) : ℝ) - 1 / (((k + M : ℕ) : ℝ) + 1) =
            1 / (((k + M : ℕ) : ℝ) * (((k + M : ℕ) : ℝ) + 1)) := by
          field_simp
          ring
        rw [heq_sub]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have htele : ∀ n : ℕ,
          ∑ k ∈ Finset.range n,
            ENNReal.ofReal (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) ≤
            ENNReal.ofReal (1 / (M : ℝ)) := by
        intro n
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · apply ENNReal.ofReal_le_ofReal
          have hreal : ∑ k ∈ Finset.range n,
              (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) =
              1 / (M : ℝ) - 1 / ((n + M : ℕ) : ℝ) := by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, ih]
              have : ((n + 1 + M : ℕ) : ℝ) = ((n + M + 1 : ℕ) : ℝ) := by congr 1; omega
              rw [this]
              ring
          rw [hreal]
          have : (0 : ℝ) ≤ 1 / ((n + M : ℕ) : ℝ) := by positivity
          linarith
        · intro k _
          have ha : (0 : ℝ) < ((k + M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hle : ((k + M : ℕ) : ℝ) ≤ ((k + M + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (k + M)
          exact sub_nonneg.mpr (one_div_le_one_div_of_le ha hle)
      have htsum_tele :
          ∑' k : ℕ, ENNReal.ofReal (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) ≤
            ENNReal.ofReal (1 / (M : ℝ)) := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le)).trans (htele _)
      calc ∑' k : ℕ, ∫⁻ x, countAbove (((k + M + 1 : ℕ) : ℝ) * h) x ∂ν
          ≤ ∑' k : ℕ, ENNReal.ofReal (j ^ 2 / h ^ 2) *
              ENNReal.ofReal (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) :=
            ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (j ^ 2 / h ^ 2) *
              ∑' k : ℕ, ENNReal.ofReal (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (j ^ 2 / h ^ 2) * ENNReal.ofReal (1 / (M : ℝ)) := by
            gcongr
    have halg : h * (e + (M : ℝ) * e + (j ^ 2 / h ^ 2) * (1 / (M : ℝ))) =
        2 * j * Real.sqrt e + (j * Real.sqrt e) / (M : ℝ) := by
      set s : ℝ := Real.sqrt e
      have hs_pos : 0 < s := hsqe
      have hs2 : e = s ^ 2 := (Real.sq_sqrt he.le).symm
      change (j / s / (M : ℝ)) *
          (e + (M : ℝ) * e + (j ^ 2 / (j / s / (M : ℝ)) ^ 2) * (1 / (M : ℝ))) =
        2 * j * s + (j * s) / (M : ℝ)
      rw [hs2]
      field_simp
      ring
    have herr : (j * Real.sqrt e) / (M : ℝ) ≤ (ε : ℝ) := by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hceil : j * Real.sqrt e / (ε : ℝ) ≤ (M : ℝ) := by
        have h1 : j * Real.sqrt e / (ε : ℝ) ≤ (Nat.ceil (j * Real.sqrt e / (ε : ℝ)) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (j * Real.sqrt e / (ε : ℝ)) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast Nat.le_succ _
        exact h1.trans h2
      rw [div_le_iff₀ hM_pos]
      have := (div_le_iff₀ hε_pos).mp hceil
      linarith
    calc ∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖v p.2 x - v p.1 x‖ ∂ν
        ≤ ENNReal.ofReal h *
            (E_I + ((M : ℝ≥0∞) * E_I +
              ENNReal.ofReal (j ^ 2 / h ^ 2) * ENNReal.ofReal (1 / (M : ℝ)))) := by
          refine (hriemann h hh).trans ?_
          rw [hsplit]
          gcongr
      _ = ENNReal.ofReal (h * (e + (M : ℝ) * e + (j ^ 2 / h ^ 2) * (1 / (M : ℝ)))) := by
          rw [hE_eq, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hh.le]
          congr 1
          ring
      _ = ENNReal.ofReal (2 * j * Real.sqrt e) + ENNReal.ofReal ((j * Real.sqrt e) / (M : ℝ)) := by
          rw [halg, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (2 * j * Real.sqrt e) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          gcongr

private lemma ae_eq_finset_sum {Ω ι M : Type*} [MeasurableSpace Ω] [AddCommMonoid M]
    {μ : Measure Ω} (s : Finset ι) {f g : ι → Ω → M} (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (fun x => ∑ i ∈ s, f i x) =ᵐ[μ] (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Finset.sum_insert ha, hx1, hx2]

private lemma lintegral_finset_sum_meas {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma lintegral_finset_sum_aemeas {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  let g : ι → Ω → ℝ≥0∞ := fun i => if hi : i ∈ s then (hf i hi).mk (f i) else 0
  have hg_meas : ∀ i ∈ s, Measurable (g i) := fun i hi => by
    simp only [g, dif_pos hi]
    exact (hf i hi).measurable_mk
  have hg_ae : ∀ i ∈ s, f i =ᵐ[μ] g i := fun i hi => by
    simp only [g, dif_pos hi]
    exact (hf i hi).ae_eq_mk
  have hsum_ae : (fun x => ∑ i ∈ s, f i x) =ᵐ[μ] (fun x => ∑ i ∈ s, g i x) :=
    ae_eq_finset_sum s hg_ae
  rw [lintegral_congr_ae hsum_ae, lintegral_finset_sum_meas μ s g hg_meas]
  exact Finset.sum_congr rfl fun i hi => lintegral_congr_ae (hg_ae i hi).symm

/-- Conditional-expectation contraction (`L7396-L7402`): `𝓙_N(J^* Z) ≤ 𝓙_N(Z)`
for any Rota path dilation `D` and sequence `Z : Fin (N + 1) → L2Space D.Ω D.ℙ`. -/
theorem dual_condExp_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N : ℕ} {B : Fin N → L2Space X ν →L[ℂ] L2Space X ν}
    (D : RotaPathDilation ν N B) (Z : Fin (N + 1) → L2Space D.Ω D.ℙ) :
    jumpDualSeminorm ν N
        (fun n x => if h : n ≤ N then (ContinuousLinearMap.adjoint D.J (Z ⟨n, Nat.lt_succ_of_le h⟩) : X → ℂ) x else 0)
      ≤ jumpDualSeminorm D.ℙ N
        (fun n ω => if h : n ≤ N then (Z ⟨n, Nat.lt_succ_of_le h⟩ : D.Ω → ℂ) ω else 0) := by
  classical
  set vJ : ℕ → X → ℂ := fun n x =>
    if h : n ≤ N then (ContinuousLinearMap.adjoint D.J (Z ⟨n, Nat.lt_succ_of_le h⟩) : X → ℂ) x else 0
  set vZ : ℕ → D.Ω → ℂ := fun n ω =>
    if h : n ≤ N then (Z ⟨n, Nat.lt_succ_of_le h⟩ : D.Ω → ℂ) ω else 0
  refine iSup₂_le fun I hE_pos => ?_
  let I' : MeasIntervalFamily D.Ω N := {
    pairs := fun ω => I.pairs (D.X0 ω)
    meas := fun p => (I.meas p).preimage D.X0_mp.measurable
    valid := fun ω p hp => I.valid (D.X0 ω) p hp
    disjoint := fun ω p q hp hq hne => I.disjoint (D.X0 ω) p q hp hq hne
  }
  have hden : ∫⁻ ω, ((I'.pairs ω).card : ℝ≥0∞) ∂D.ℙ = ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν := by
    have hmeas := measurable_family_card I
    calc ∫⁻ ω, ((I'.pairs ω).card : ℝ≥0∞) ∂D.ℙ
        = ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂(D.ℙ.map D.X0) :=
          (lintegral_map hmeas D.X0_mp.measurable).symm
      _ = ∫⁻ x, ((I.pairs x).card : ℝ≥0∞) ∂ν := by rw [D.X0_mp.map_eq]
  have hE'_pos : 0 < ∫⁻ ω, ((I'.pairs ω).card : ℝ≥0∞) ∂D.ℙ := by rwa [hden]
  have hnum :
      ∫⁻ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖vJ p.2 x - vJ p.1 x‖ ∂ν ≤
      ∫⁻ ω, ∑ p ∈ I'.pairs ω, ENNReal.ofReal ‖vZ p.2 ω - vZ p.1 ω‖ ∂D.ℙ := by
    let w : (ℕ × ℕ) → X → ℝ≥0∞ := fun p => Set.indicator {x : X | p ∈ I.pairs x} (fun _ => 1)
    have hw_meas : ∀ p, Measurable (w p) := fun p => measurable_const.indicator (I.meas p)
    have hsum_J : ∀ x, ∑ p ∈ I.pairs x, ENNReal.ofReal ‖vJ p.2 x - vJ p.1 x‖ =
        ∑ p ∈ allPairs N, w p x * ENNReal.ofReal ‖vJ p.2 x - vJ p.1 x‖ := by
      intro x
      have hsub : I.pairs x ⊆ allPairs N := fun p hp => mem_allPairs.mpr (I.valid x p hp)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp [w, hp]
      · intro p _ hp
        simp [w, hp]
    have hsum_Z : ∀ ω, ∑ p ∈ I'.pairs ω, ENNReal.ofReal ‖vZ p.2 ω - vZ p.1 ω‖ =
        ∑ p ∈ allPairs N, w p (D.X0 ω) * ENNReal.ofReal ‖vZ p.2 ω - vZ p.1 ω‖ := by
      intro ω
      have hsub : I'.pairs ω ⊆ allPairs N := fun p hp => mem_allPairs.mpr (I'.valid ω p hp)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp [w, I', hp]
      · intro p _ hp
        simp [w, I', hp]
    simp_rw [hsum_J, hsum_Z]
    have hae_J : ∀ p ∈ allPairs N,
        AEMeasurable (fun x => w p x * ENNReal.ofReal ‖vJ p.2 x - vJ p.1 x‖) ν := by
      intro p hp
      obtain ⟨h12, h2N⟩ := mem_allPairs.mp hp
      have h1N : p.1 ≤ N := le_trans (le_of_lt h12) h2N
      have hv1 : AEMeasurable (vJ p.1) ν := by
        simpa [vJ, h1N] using
          (Lp.aestronglyMeasurable (ContinuousLinearMap.adjoint D.J (Z ⟨p.1, Nat.lt_succ_of_le h1N⟩))).aemeasurable
      have hv2 : AEMeasurable (vJ p.2) ν := by
        simpa [vJ, h2N] using
          (Lp.aestronglyMeasurable (ContinuousLinearMap.adjoint D.J (Z ⟨p.2, Nat.lt_succ_of_le h2N⟩))).aemeasurable
      exact (hw_meas p).aemeasurable.mul ((hv2.sub hv1).norm.ennreal_ofReal)
    have hae_Z : ∀ p ∈ allPairs N,
        AEMeasurable (fun ω => w p (D.X0 ω) * ENNReal.ofReal ‖vZ p.2 ω - vZ p.1 ω‖) D.ℙ := by
      intro p hp
      obtain ⟨h12, h2N⟩ := mem_allPairs.mp hp
      have h1N : p.1 ≤ N := le_trans (le_of_lt h12) h2N
      have hv1 : AEMeasurable (vZ p.1) D.ℙ := by
        simpa [vZ, h1N] using (Lp.aestronglyMeasurable (Z ⟨p.1, Nat.lt_succ_of_le h1N⟩)).aemeasurable
      have hv2 : AEMeasurable (vZ p.2) D.ℙ := by
        simpa [vZ, h2N] using (Lp.aestronglyMeasurable (Z ⟨p.2, Nat.lt_succ_of_le h2N⟩)).aemeasurable
      exact ((hw_meas p).comp D.X0_mp.measurable).aemeasurable.mul ((hv2.sub hv1).norm.ennreal_ofReal)
    rw [lintegral_finset_sum_aemeas ν (allPairs N) hae_J,
      lintegral_finset_sum_aemeas D.ℙ (allPairs N) hae_Z]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h12, h2N⟩ := mem_allPairs.mp hp
    have h1N : p.1 ≤ N := le_trans (le_of_lt h12) h2N
    let d : L2Space D.Ω D.ℙ := Z ⟨p.2, Nat.lt_succ_of_le h2N⟩ - Z ⟨p.1, Nat.lt_succ_of_le h1N⟩
    have hJ_sub :
        (fun x => w p x * ENNReal.ofReal ‖vJ p.2 x - vJ p.1 x‖) =ᵐ[ν]
        (fun x => w p x * ENNReal.ofReal ‖(ContinuousLinearMap.adjoint D.J d : X → ℂ) x‖) := by
      have hlin : ContinuousLinearMap.adjoint D.J d =
          ContinuousLinearMap.adjoint D.J (Z ⟨p.2, Nat.lt_succ_of_le h2N⟩) -
          ContinuousLinearMap.adjoint D.J (Z ⟨p.1, Nat.lt_succ_of_le h1N⟩) := by
        simp [d, map_sub]
      filter_upwards [Lp.coeFn_sub
        (ContinuousLinearMap.adjoint D.J (Z ⟨p.2, Nat.lt_succ_of_le h2N⟩))
        (ContinuousLinearMap.adjoint D.J (Z ⟨p.1, Nat.lt_succ_of_le h1N⟩))] with x hx
      simp only [vJ, dif_pos h2N, dif_pos h1N, hlin]
      rw [hx]
      rfl
    have hZ_sub :
        (fun ω => w p (D.X0 ω) * ENNReal.ofReal ‖(d : D.Ω → ℂ) ω‖) =ᵐ[D.ℙ]
        (fun ω => w p (D.X0 ω) * ENNReal.ofReal ‖vZ p.2 ω - vZ p.1 ω‖) := by
      filter_upwards [Lp.coeFn_sub
        (Z ⟨p.2, Nat.lt_succ_of_le h2N⟩) (Z ⟨p.1, Nat.lt_succ_of_le h1N⟩)] with ω hω
      simp only [vZ, dif_pos h2N, dif_pos h1N, d]
      rw [hω]
      rfl
    calc ∫⁻ x, w p x * ENNReal.ofReal ‖vJ p.2 x - vJ p.1 x‖ ∂ν
        = ∫⁻ x, w p x * ENNReal.ofReal ‖(ContinuousLinearMap.adjoint D.J d : X → ℂ) x‖ ∂ν :=
          lintegral_congr_ae hJ_sub
      _ ≤ ∫⁻ ω, w p (D.X0 ω) * ENNReal.ofReal ‖(d : D.Ω → ℂ) ω‖ ∂D.ℙ :=
          D.jensen_l1 d (w p) (hw_meas p)
      _ = ∫⁻ ω, w p (D.X0 ω) * ENNReal.ofReal ‖vZ p.2 ω - vZ p.1 ω‖ ∂D.ℙ :=
          lintegral_congr_ae hZ_sub
  refine le_trans ?_ (le_iSup₂_of_le I' hE'_pos le_rfl)
  rw [hden]
  exact ENNReal.div_le_div_right hnum _





































































































/-! ### Private stopping-time and orthogonality helpers for `martingale_jump_l2_direct` -/

private lemma measurableSet_norm_sub_le' {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → ℂ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) (ε : ℝ) :
    MeasurableSet {ω | ‖f ω - g ω‖ ≤ ε} :=
  measurableSet_le (hf.sub hg).norm.measurable measurable_const

private lemma measurableSet_norm_sub_lt' {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → ℂ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) (ε : ℝ) :
    MeasurableSet {ω | ε < ‖f ω - g ω‖} :=
  measurableSet_lt measurable_const (hf.sub hg).norm.measurable

private lemma measurableSet_finset_biInter' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ s, MeasurableSet (f i)) :
    MeasurableSet (⋂ i ∈ s, f i) :=
  MeasurableSet.biInter s.countable_toSet hf

open Classical in
private def firstJumpSet {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (start : ℕ) (hstart : start ≤ N) (ω : Ω) : Finset ℕ :=
  (Finset.Icc start N).filter (fun k =>
    if hk : k ≤ N then
      ε < ‖M ⟨k, Nat.lt_succ_of_le hk⟩ ω - M ⟨start, Nat.lt_succ_of_le hstart⟩ ω‖
    else False)

private def firstJumpFrom {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (start : ℕ) (hstart : start ≤ N) (ω : Ω) : ℕ :=
  let s := firstJumpSet M ε start hstart ω
  if hs : s.Nonempty then s.min' hs else N

private lemma firstJumpFrom_congr {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    {s₁ s₂ : ℕ} (h : s₁ = s₂) (h1 : s₁ ≤ N) (h2 : s₂ ≤ N) (ω : Ω) :
    firstJumpFrom M ε s₁ h1 ω = firstJumpFrom M ε s₂ h2 ω := by
  subst h
  rfl

private lemma firstJumpFrom_ge {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (start : ℕ) (hstart : start ≤ N) (ω : Ω) :
    start ≤ firstJumpFrom M ε start hstart ω := by
  unfold firstJumpFrom
  dsimp only
  split_ifs with hs
  · have hmem := Finset.min'_mem _ hs
    dsimp only [firstJumpSet] at hmem
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  · exact hstart

private lemma firstJumpFrom_le {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (start : ℕ) (hstart : start ≤ N) (ω : Ω) :
    firstJumpFrom M ε start hstart ω ≤ N := by
  unfold firstJumpFrom
  dsimp only
  split_ifs with hs
  · have hmem := Finset.min'_mem _ hs
    dsimp only [firstJumpSet] at hmem
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  · exact le_rfl

private lemma firstJumpFrom_norm_le_of_lt {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (start : ℕ) (hstart : start ≤ N) (ω : Ω) {k : ℕ}
    (hk1 : start ≤ k) (hk2 : k < firstJumpFrom M ε start hstart ω) (hkN : k ≤ N) :
    ‖M ⟨k, Nat.lt_succ_of_le hkN⟩ ω - M ⟨start, Nat.lt_succ_of_le hstart⟩ ω‖ ≤ ε := by
  by_contra hlt
  push_neg at hlt
  let s := firstJumpSet M ε start hstart ω
  have hmem : k ∈ s := by
    simp only [s, firstJumpSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk1, hkN⟩, by rw [dif_pos hkN]; exact hlt⟩
  have hs : s.Nonempty := ⟨k, hmem⟩
  have hmin : firstJumpFrom M ε start hstart ω = s.min' hs := by
    unfold firstJumpFrom
    exact dif_pos hs
  have hle : s.min' hs ≤ k := Finset.min'_le s k hmem
  omega

private lemma firstJumpFrom_lt_norm_gt {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (start : ℕ) (hstart : start ≤ N) (ω : Ω)
    (hlt : firstJumpFrom M ε start hstart ω < N) :
    ε < ‖M ⟨firstJumpFrom M ε start hstart ω, Nat.lt_succ_of_le (firstJumpFrom_le M ε start hstart ω)⟩ ω -
      M ⟨start, Nat.lt_succ_of_le hstart⟩ ω‖ := by
  let s := firstJumpSet M ε start hstart ω
  have hs : s.Nonempty := by
    by_contra hne
    have hEq : firstJumpFrom M ε start hstart ω = N := by
      unfold firstJumpFrom
      exact dif_neg hne
    omega
  have hEq : firstJumpFrom M ε start hstart ω = s.min' hs := by
    unfold firstJumpFrom
    exact dif_pos hs
  have hmem : s.min' hs ∈ firstJumpSet M ε start hstart ω := Finset.min'_mem s hs
  rw [firstJumpSet, Finset.mem_filter, Finset.mem_Icc] at hmem
  have hle : s.min' hs ≤ N := hmem.1.2
  have hcond := hmem.2
  rw [dif_pos hle] at hcond
  have hfin : (⟨firstJumpFrom M ε start hstart ω,
      Nat.lt_succ_of_le (firstJumpFrom_le M ε start hstart ω)⟩ : Fin (N + 1)) =
      ⟨s.min' hs, Nat.lt_succ_of_le hle⟩ := Fin.ext hEq
  rw [hfin]
  exact hcond

private lemma firstJumpFrom_gt_of_lt {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) {ε : ℝ}
    (hε : 0 < ε) (start : ℕ) (hstart : start < N) (ω : Ω) :
    start < firstJumpFrom M ε start hstart.le ω := by
  have hge := firstJumpFrom_ge M ε start hstart.le ω
  by_contra hle
  have heq : firstJumpFrom M ε start hstart.le ω = start := by omega
  have hlt : firstJumpFrom M ε start hstart.le ω < N := by omega
  have hbig := firstJumpFrom_lt_norm_gt M ε start hstart.le ω hlt
  have hfin : (⟨firstJumpFrom M ε start hstart.le ω,
      Nat.lt_succ_of_le (firstJumpFrom_le M ε start hstart.le ω)⟩ : Fin (N + 1)) =
      ⟨start, Nat.lt_succ_of_le hstart.le⟩ := Fin.ext heq
  rw [hfin, sub_self, norm_zero] at hbig
  linarith

private lemma firstJumpFrom_eq_iff_lt {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    {start k : ℕ} (hsk : start ≤ k) (hkN : k < N) (ω : Ω) :
    firstJumpFrom M ε start (by omega) ω = k ↔
      (∀ j : Fin (N + 1), start ≤ j.1 → j.1 < k →
        ‖M j ω - M ⟨start, by omega⟩ ω‖ ≤ ε) ∧
      ε < ‖M ⟨k, by omega⟩ ω - M ⟨start, by omega⟩ ω‖ := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      exact firstJumpFrom_norm_le_of_lt M ε start (by omega) ω hj1 (by omega) (Nat.le_of_lt_succ j.2)
    · have hbig := firstJumpFrom_lt_norm_gt M ε start (by omega) ω (by omega)
      have hfin : (⟨firstJumpFrom M ε start (by omega) ω,
          Nat.lt_succ_of_le (firstJumpFrom_le M ε start (by omega) ω)⟩ : Fin (N + 1)) =
          ⟨k, by omega⟩ := Fin.ext heq
      rwa [hfin] at hbig
  · rintro ⟨hsmall, hbig⟩
    let s := firstJumpSet M ε start (by omega) ω
    have hk_mem : k ∈ s := by
      simp only [s, firstJumpSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hsk, by omega⟩, by rw [dif_pos (by omega)]; exact hbig⟩
    have hs : s.Nonempty := ⟨k, hk_mem⟩
    have hEq : firstJumpFrom M ε start (by omega) ω = s.min' hs := by
      unfold firstJumpFrom
      exact dif_pos hs
    rw [hEq]
    have hle : s.min' hs ≤ k := Finset.min'_le s k hk_mem
    by_contra hne
    have hlt : s.min' hs < k := by omega
    have hmem : s.min' hs ∈ firstJumpSet M ε start (by omega) ω := Finset.min'_mem s hs
    rw [firstJumpSet, Finset.mem_filter, Finset.mem_Icc] at hmem
    have hge : start ≤ s.min' hs := hmem.1.1
    have hleN : s.min' hs ≤ N := hmem.1.2
    have hcond := hmem.2
    rw [dif_pos hleN] at hcond
    have hsm := hsmall ⟨s.min' hs, Nat.lt_succ_of_le hleN⟩ hge hlt
    linarith

private lemma firstJumpFrom_eq_N_iff {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    {start : ℕ} (hstart : start ≤ N) (ω : Ω) :
    firstJumpFrom M ε start hstart ω = N ↔
      ∀ j : Fin (N + 1), start ≤ j.1 → j.1 < N →
        ‖M j ω - M ⟨start, Nat.lt_succ_of_le hstart⟩ ω‖ ≤ ε := by
  constructor
  · intro heq j hj1 hj2
    exact firstJumpFrom_norm_le_of_lt M ε start hstart ω hj1 (by omega) (Nat.le_of_lt_succ j.2)
  · intro hsmall
    by_contra hne
    have hlt : firstJumpFrom M ε start hstart ω < N := by
      have := firstJumpFrom_le M ε start hstart ω
      omega
    have hge := firstJumpFrom_ge M ε start hstart ω
    have hbig := firstJumpFrom_lt_norm_gt M ε start hstart ω hlt
    have hsm := hsmall
      ⟨firstJumpFrom M ε start hstart ω, Nat.lt_succ_of_le (firstJumpFrom_le M ε start hstart ω)⟩
      hge hlt
    linarith

private lemma firstJumpFrom_measurableSet_eq {Ω : Type*} {N : ℕ}
    {𝒢 : Fin (N + 1) → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢)
    {M : Fin (N + 1) → Ω → ℂ} (hM_sm : ∀ k, StronglyMeasurable[𝒢 k] (M k))
    (ε : ℝ) {start : ℕ} (k : Fin (N + 1)) (hsk : start ≤ k.1) :
    MeasurableSet[𝒢 k] {ω | firstJumpFrom M ε start (by omega) ω = k.1} := by
  have hstartN : start ≤ N := Nat.le_trans hsk (Nat.le_of_lt_succ k.2)
  have hstart_sm : StronglyMeasurable[𝒢 k] (M ⟨start, Nat.lt_succ_of_le hstartN⟩) :=
    (hM_sm ⟨start, Nat.lt_succ_of_le hstartN⟩).mono
      (h𝒢_mono (show (⟨start, Nat.lt_succ_of_le hstartN⟩ : Fin (N + 1)) ≤ k by
        change start ≤ k.1; exact hsk))
  by_cases hkN : k.1 < N
  · let Jset : Finset (Fin (N + 1)) := Finset.univ.filter (fun j => start ≤ j.1 ∧ j.1 < k.1)
    have heq : {ω | firstJumpFrom M ε start hstartN ω = k.1} =
        (⋂ j ∈ Jset, {ω | ‖M j ω - M ⟨start, Nat.lt_succ_of_le hstartN⟩ ω‖ ≤ ε}) ∩
        {ω | ε < ‖M ⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.2)⟩ ω -
          M ⟨start, Nat.lt_succ_of_le hstartN⟩ ω‖} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Jset, Finset.mem_filter,
        Finset.mem_univ, true_and, and_imp, firstJumpFrom_eq_iff_lt M ε hsk hkN ω]
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine @measurableSet_finset_biInter' Ω (Fin (N + 1)) (𝒢 k) Jset _ fun j hj => ?_
      have hj' : start ≤ j.1 ∧ j.1 < k.1 := (Finset.mem_filter.mp hj).2
      have hj_sm : StronglyMeasurable[𝒢 k] (M j) :=
        (hM_sm j).mono (h𝒢_mono (show j ≤ k by change j.1 ≤ k.1; omega))
      exact @measurableSet_norm_sub_le' Ω (𝒢 k) _ _ hj_sm hstart_sm ε
    · have hk_sm : StronglyMeasurable[𝒢 k]
          (M ⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.2)⟩) := hM_sm k
      exact @measurableSet_norm_sub_lt' Ω (𝒢 k) _ _ hk_sm hstart_sm ε
  · have hk_eq : k.1 = N := by omega
    let Jset : Finset (Fin (N + 1)) := Finset.univ.filter (fun j => start ≤ j.1 ∧ j.1 < N)
    have heq : {ω | firstJumpFrom M ε start hstartN ω = k.1} =
        ⋂ j ∈ Jset, {ω | ‖M j ω - M ⟨start, Nat.lt_succ_of_le hstartN⟩ ω‖ ≤ ε} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Jset, Finset.mem_filter, Finset.mem_univ,
        true_and, and_imp, hk_eq, firstJumpFrom_eq_N_iff M ε hstartN ω]
    rw [heq]
    refine @measurableSet_finset_biInter' Ω (Fin (N + 1)) (𝒢 k) Jset _ fun j hj => ?_
    have hj' : start ≤ j.1 ∧ j.1 < N := (Finset.mem_filter.mp hj).2
    have hj_sm : StronglyMeasurable[𝒢 k] (M j) :=
      (hM_sm j).mono (h𝒢_mono (show j ≤ k by change j.1 ≤ k.1; omega))
    exact @measurableSet_norm_sub_le' Ω (𝒢 k) _ _ hj_sm hstart_sm ε

open Classical in
private def greedyStop {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ) :
    ℕ → Ω → ℕ
  | 0, _ => 0
  | r + 1, ω =>
    let prev := greedyStop M ε r ω
    if hprev : prev ≤ N then firstJumpFrom M ε prev hprev ω else N

private lemma greedyStop_le {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (r : ℕ) (ω : Ω) : greedyStop M ε r ω ≤ N := by
  cases r with
  | zero => exact Nat.zero_le N
  | succ r =>
    simp only [greedyStop]
    split_ifs with h
    · exact firstJumpFrom_le M ε _ h ω
    · exact le_rfl

private lemma greedyStop_succ {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ)
    (r : ℕ) (ω : Ω) :
    greedyStop M ε (r + 1) ω =
      firstJumpFrom M ε (greedyStop M ε r ω) (greedyStop_le M ε r ω) ω := by
  simp only [greedyStop, dif_pos (greedyStop_le M ε r ω)]

private lemma greedyStop_mono {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) (ε : ℝ) (ω : Ω) :
    Monotone (fun r => greedyStop M ε r ω) :=
  monotone_nat_of_le_succ fun r => by
    rw [greedyStop_succ]
    exact firstJumpFrom_ge M ε _ _ ω

private lemma greedyStop_N {Ω : Type*} {N : ℕ} (M : Fin (N + 1) → Ω → ℂ) {ε : ℝ}
    (hε : 0 < ε) (ω : Ω) : greedyStop M ε N ω = N := by
  have hge : ∀ r : ℕ, min r N ≤ greedyStop M ε r ω := by
    intro r
    induction r with
    | zero => simp [greedyStop]
    | succ r ih =>
      rw [greedyStop_succ]
      by_cases hlt : greedyStop M ε r ω < N
      · have hgt := firstJumpFrom_gt_of_lt M hε (greedyStop M ε r ω) hlt ω
        have hr : r ≤ greedyStop M ε r ω := by omega
        omega
      · have hEq : greedyStop M ε r ω = N := by
          have := greedyStop_le M ε r ω
          omega
        have h1 := firstJumpFrom_ge M ε (greedyStop M ε r ω) (greedyStop_le M ε r ω) ω
        omega
  exact le_antisymm (greedyStop_le M ε N ω) (by simpa using hge N)

private lemma greedyStop_measurableSet_eq {Ω : Type*} {N : ℕ}
    {𝒢 : Fin (N + 1) → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢)
    {M : Fin (N + 1) → Ω → ℂ} (hM_sm : ∀ k, StronglyMeasurable[𝒢 k] (M k))
    (ε : ℝ) :
    ∀ (r : ℕ) (k : Fin (N + 1)), MeasurableSet[𝒢 k] {ω | greedyStop M ε r ω = k.1} := by
  intro r
  induction r with
  | zero =>
    intro k
    simp only [greedyStop]
    by_cases hk : 0 = k.1
    · have heq : {ω : Ω | (0 : ℕ) = k.1} = Set.univ := by ext ω; simp [hk]
      rw [heq]
      exact @MeasurableSet.univ Ω (𝒢 k)
    · have heq : {ω : Ω | (0 : ℕ) = k.1} = ∅ := by ext ω; simp [hk]
      rw [heq]
      exact @MeasurableSet.empty Ω (𝒢 k)
  | succ r ih =>
    intro k
    have heq : {ω | greedyStop M ε (r + 1) ω = k.1} =
        ⋃ s : Fin (k.1 + 1),
          ({ω | greedyStop M ε r ω = s.1} ∩
            {ω | firstJumpFrom M ε s.1 (Nat.le_trans (Nat.le_of_lt_succ s.2) (Nat.le_of_lt_succ k.2)) ω = k.1}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        have hle : greedyStop M ε r ω ≤ k.1 := by
          have h1 : greedyStop M ε r ω ≤ greedyStop M ε (r + 1) ω :=
            greedyStop_mono M ε ω (Nat.le_succ r)
          omega
        refine ⟨⟨greedyStop M ε r ω, Nat.lt_succ_of_le hle⟩, rfl, ?_⟩
        rw [← greedyStop_succ]
        exact h
      · rintro ⟨s, hs, hjump⟩
        rw [greedyStop_succ,
          firstJumpFrom_congr M ε hs (greedyStop_le M ε r ω)
            (Nat.le_trans (Nat.le_of_lt_succ s.2) (Nat.le_of_lt_succ k.2)) ω]
        exact hjump
    rw [heq]
    refine MeasurableSet.iUnion fun s => MeasurableSet.inter ?_ ?_
    · have hsk : s.1 ≤ k.1 := Nat.le_of_lt_succ s.2
      have hsN : s.1 < N + 1 := lt_of_le_of_lt hsk k.2
      have hs_le : (⟨s.1, hsN⟩ : Fin (N + 1)) ≤ k := by change s.1 ≤ k.1; exact hsk
      exact h𝒢_mono hs_le _ (ih ⟨s.1, hsN⟩)
    · exact firstJumpFrom_measurableSet_eq h𝒢_mono hM_sm ε k (Nat.le_of_lt_succ s.2)

private lemma greedyStop_measurableSet_le {Ω : Type*} {N : ℕ}
    {𝒢 : Fin (N + 1) → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢)
    {M : Fin (N + 1) → Ω → ℂ} (hM_sm : ∀ k, StronglyMeasurable[𝒢 k] (M k))
    (ε : ℝ) (r : ℕ) (k : Fin (N + 1)) :
    MeasurableSet[𝒢 k] {ω | greedyStop M ε r ω ≤ k.1} := by
  have heq : {ω | greedyStop M ε r ω ≤ k.1} =
      ⋃ s : Fin (k.1 + 1), {ω | greedyStop M ε r ω = s.1} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h; exact ⟨⟨greedyStop M ε r ω, Nat.lt_succ_of_le h⟩, rfl⟩
    · rintro ⟨s, hs⟩; omega
  rw [heq]
  refine MeasurableSet.iUnion fun s => ?_
  have hsk : s.1 ≤ k.1 := Nat.le_of_lt_succ s.2
  have hsN : s.1 < N + 1 := lt_of_le_of_lt hsk k.2
  have hs_le : (⟨s.1, hsN⟩ : Fin (N + 1)) ≤ k := by change s.1 ≤ k.1; exact hsk
  exact h𝒢_mono hs_le _ (greedyStop_measurableSet_eq h𝒢_mono hM_sm ε r ⟨s.1, hsN⟩)

private lemma jumpCount_le_greedy_card {Ω : Type*} {N : ℕ}
    (M : Fin (N + 1) → Ω → ℂ) {lam : ℝ} (hlam : 0 < lam) (ω : Ω) :
    jumpCountOn (fun k => if hk : k ≤ N then M ⟨k, Nat.lt_succ_of_le hk⟩ ω else 0) (Set.Iic N) lam ≤
      ((Finset.univ.filter (fun r : Fin N =>
        lam / 2 < ‖M ⟨greedyStop M (lam / 2) (r.1 + 1) ω, Nat.lt_succ_of_le (greedyStop_le M (lam / 2) (r.1 + 1) ω)⟩ ω -
          M ⟨greedyStop M (lam / 2) r.1 ω, Nat.lt_succ_of_le (greedyStop_le M (lam / 2) r.1 ω)⟩ ω‖)).card : ℕ∞) := by
  classical
  set ε : ℝ := lam / 2
  have hε : 0 < ε := by positivity
  have hlam_eq : lam = 2 * ε := by simp only [ε]; ring
  let τ : ℕ → ℕ := fun r => greedyStop M ε r ω
  have hτ_le : ∀ r, τ r ≤ N := fun r => greedyStop_le M ε r ω
  have hτ_mono : Monotone τ := greedyStop_mono M ε ω
  have hτ_N : τ N = N := greedyStop_N M hε ω
  refine iSup₂_le fun m ⟨c⟩ => ?_
  have hfind : ∀ j : Fin m, ∃ r : Fin N,
      τ r.1 ≤ c.left j ∧ c.left j < τ (r.1 + 1) := by
    intro j
    have hltN : c.left j < N := lt_of_lt_of_le (c.lt_pair j) (c.right_mem j)
    let S : Finset ℕ := (Finset.range N).filter (fun r => τ r ≤ c.left j)
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simp [τ, greedyStop]⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    let r0 : ℕ := S.max' hSne
    have hr0_mem : r0 ∈ S := Finset.max'_mem S hSne
    have hr0_lt : r0 < N := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
    have hr0_le : τ r0 ≤ c.left j := (Finset.mem_filter.mp hr0_mem).2
    have hr0_next : c.left j < τ (r0 + 1) := by
      by_cases hN : r0 + 1 = N
      · rw [hN, hτ_N]; exact hltN
      · by_contra hle
        push_neg at hle
        have hmem1 : r0 + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hle⟩
        have := Finset.le_max' S (r0 + 1) hmem1
        omega
    exact ⟨⟨r0, hr0_lt⟩, hr0_le, hr0_next⟩
  let r_of : Fin m → Fin N := fun j => Classical.choose (hfind j)
  have hr_spec : ∀ j : Fin m, τ (r_of j).1 ≤ c.left j ∧ c.left j < τ ((r_of j).1 + 1) :=
    fun j => Classical.choose_spec (hfind j)
  have hright_ge : ∀ j : Fin m, τ ((r_of j).1 + 1) ≤ c.right j := by
    intro j
    by_contra hlt
    push_neg at hlt
    have hlj_le : c.left j ≤ N := le_trans (le_of_lt (c.lt_pair j)) (c.right_mem j)
    have hrj_le : c.right j ≤ N := c.right_mem j
    have h1 : ‖M ⟨c.left j, Nat.lt_succ_of_le hlj_le⟩ ω -
        M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖ ≤ ε := by
      have hsucc := greedyStop_succ M ε (r_of j).1 ω
      exact firstJumpFrom_norm_le_of_lt M ε (τ (r_of j).1) (hτ_le _) ω
        (hr_spec j).1 (hsucc ▸ (hr_spec j).2) hlj_le
    have h2 : ‖M ⟨c.right j, Nat.lt_succ_of_le hrj_le⟩ ω -
        M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖ ≤ ε := by
      have hsucc := greedyStop_succ M ε (r_of j).1 ω
      exact firstJumpFrom_norm_le_of_lt M ε (τ (r_of j).1) (hτ_le _) ω
        (le_trans (hr_spec j).1 (le_of_lt (c.lt_pair j))) (hsucc ▸ hlt) hrj_le
    have htri : ‖M ⟨c.right j, Nat.lt_succ_of_le hrj_le⟩ ω -
        M ⟨c.left j, Nat.lt_succ_of_le hlj_le⟩ ω‖ ≤ lam := by
      calc ‖M ⟨c.right j, Nat.lt_succ_of_le hrj_le⟩ ω -
            M ⟨c.left j, Nat.lt_succ_of_le hlj_le⟩ ω‖
          ≤ ‖M ⟨c.right j, Nat.lt_succ_of_le hrj_le⟩ ω -
              M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖ +
            ‖M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω -
              M ⟨c.left j, Nat.lt_succ_of_le hlj_le⟩ ω‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖M ⟨c.right j, Nat.lt_succ_of_le hrj_le⟩ ω -
              M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖ +
            ‖M ⟨c.left j, Nat.lt_succ_of_le hlj_le⟩ ω -
              M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖ := by
            congr 1
            exact norm_sub_rev _ _
        _ ≤ ε + ε := add_le_add h2 h1
        _ = lam := by linarith
    have hbig := c.large j
    simp only [dif_pos hrj_le, dif_pos hlj_le] at hbig
    linarith
  have hr_mem : ∀ j : Fin m, r_of j ∈ Finset.univ.filter (fun r : Fin N =>
      ε < ‖M ⟨τ (r.1 + 1), Nat.lt_succ_of_le (hτ_le _)⟩ ω -
        M ⟨τ r.1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hltN : τ ((r_of j).1 + 1) < N
    · have hsucc := greedyStop_succ M ε (r_of j).1 ω
      have hbig := firstJumpFrom_lt_norm_gt M ε (τ (r_of j).1) (hτ_le _) ω (hsucc ▸ hltN)
      have hfin : (⟨firstJumpFrom M ε (τ (r_of j).1) (hτ_le _) ω,
          Nat.lt_succ_of_le (firstJumpFrom_le M ε (τ (r_of j).1) (hτ_le _) ω)⟩ : Fin (N + 1)) =
          ⟨τ ((r_of j).1 + 1), Nat.lt_succ_of_le (hτ_le _)⟩ := Fin.ext hsucc.symm
      rwa [hfin] at hbig
    · have hEqN : τ ((r_of j).1 + 1) = N := le_antisymm (hτ_le _) (by omega)
      have hrj_eq : c.right j = τ ((r_of j).1 + 1) := by
        have h1 := hright_ge j
        have h2 : c.right j ≤ N := c.right_mem j
        omega
      have hlj_le : c.left j ≤ N := le_trans (le_of_lt (c.lt_pair j)) (c.right_mem j)
      have hrj_le : c.right j ≤ N := c.right_mem j
      have h1 : ‖M ⟨c.left j, Nat.lt_succ_of_le hlj_le⟩ ω -
          M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖ ≤ ε := by
        have hsucc := greedyStop_succ M ε (r_of j).1 ω
        exact firstJumpFrom_norm_le_of_lt M ε (τ (r_of j).1) (hτ_le _) ω
          (hr_spec j).1 (hsucc ▸ (hr_spec j).2) hlj_le
      have hbig := c.large j
      simp only [dif_pos hrj_le, dif_pos hlj_le] at hbig
      have hfin : (⟨c.right j, Nat.lt_succ_of_le hrj_le⟩ : Fin (N + 1)) =
          ⟨τ ((r_of j).1 + 1), Nat.lt_succ_of_le (hτ_le _)⟩ := Fin.ext hrj_eq
      rw [hfin] at hbig
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (M ⟨τ ((r_of j).1 + 1), Nat.lt_succ_of_le (hτ_le _)⟩ ω)
        (M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω)
        (M ⟨c.left j, Nat.lt_succ_of_le hlj_le⟩ ω)
      rw [norm_sub_rev (M ⟨τ (r_of j).1, Nat.lt_succ_of_le (hτ_le _)⟩ ω)] at htri
      linarith
  have hr_inj : Function.Injective r_of := by
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hright_ge j₁
      have h2 := chain_right_le_left c hlt
      have h3 := (hr_spec j₂).2
      rw [heq] at h1
      omega
    · have h1 := hright_ge j₂
      have h2 := chain_right_le_left c hlt
      have h3 := (hr_spec j₁).2
      rw [heq] at h3
      omega
  have hcard_le : m ≤ (Finset.univ.filter (fun r : Fin N =>
      ε < ‖M ⟨τ (r.1 + 1), Nat.lt_succ_of_le (hτ_le _)⟩ ω -
        M ⟨τ r.1, Nat.lt_succ_of_le (hτ_le _)⟩ ω‖)).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = (Finset.univ.image r_of).card := (Finset.card_image_of_injective _ hr_inj).symm
      _ ≤ _ := Finset.card_le_card (fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
        exact hr_mem j)
  exact_mod_cast hcard_le

private lemma jumpCountOn_rev {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (u v : ℕ → E) (hrev : ∀ n ≤ N, u n = v (N - n)) (lam : ℝ) :
    jumpCountOn u (Set.Iic N) lam = jumpCountOn v (Set.Iic N) lam := by
  have hdir : ∀ (a b : ℕ → E), (∀ n ≤ N, a n = b (N - n)) →
      jumpCountOn a (Set.Iic N) lam ≤ jumpCountOn b (Set.Iic N) lam := by
    intro a b hab
    refine iSup₂_le fun m ⟨c⟩ => ?_
    refine le_iSup₂_of_le m ⟨{
      left := fun j => N - c.right ⟨m - 1 - j.1, by omega⟩
      right := fun j => N - c.left ⟨m - 1 - j.1, by omega⟩
      left_mem := fun j => by change N - c.right _ ≤ N; omega
      right_mem := fun j => by change N - c.left _ ≤ N; omega
      lt_pair := fun j => by
        have h1 := c.lt_pair ⟨m - 1 - j.1, by omega⟩
        have h2 : c.right ⟨m - 1 - j.1, by omega⟩ ≤ N := c.right_mem _
        omega
      ordered := fun j hj => by
        dsimp only
        have hord := c.ordered ⟨m - 1 - (j.1 + 1), by omega⟩ (by dsimp; omega)
        have hfin : (⟨m - 1 - (j.1 + 1) + 1, by omega⟩ : Fin m) = ⟨m - 1 - j.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin] at hord
        exact Nat.sub_le_sub_left hord N
      large := fun j => by
        have h1 : c.left ⟨m - 1 - j.1, by omega⟩ ≤ N := c.left_mem _
        have h2 : c.right ⟨m - 1 - j.1, by omega⟩ ≤ N := c.right_mem _
        rw [← hab _ h1, ← hab _ h2, norm_sub_rev]
        exact c.large ⟨m - 1 - j.1, by omega⟩
    }⟩ le_rfl
  apply le_antisymm
  · exact hdir u v hrev
  · refine hdir v u fun n hn => ?_
    have := hrev (N - n) (by omega)
    rw [Nat.sub_sub_self hn] at this
    exact this.symm

private lemma fin_sub_eq_sum_ite {N : ℕ} (f : Fin (N + 1) → ℂ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ N) :
    f ⟨b, Nat.lt_succ_of_le hb⟩ - f ⟨a, by omega⟩ =
      ∑ k : Fin N, if a ≤ k.1 ∧ k.1 < b then f k.succ - f k.castSucc else 0 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'
      simp only [sub_self]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ (b + 1 ≤ k.1 ∧ k.1 < b + 1) := by omega
      simp [this]
    · have hab0 : a ≤ b := by omega
      have hb0 : b ≤ N := by omega
      have hprev := ih hab0 hb0
      have hsplit : ∑ k : Fin N, (if a ≤ k.1 ∧ k.1 < b + 1 then f k.succ - f k.castSucc else 0) =
          (∑ k : Fin N, (if a ≤ k.1 ∧ k.1 < b then f k.succ - f k.castSucc else 0)) +
          (f ⟨b + 1, Nat.lt_succ_of_le hb⟩ - f ⟨b, Nat.lt_succ_of_le hb0⟩) := by
        have hstep : ∀ k : Fin N,
            (if a ≤ k.1 ∧ k.1 < b + 1 then f k.succ - f k.castSucc else 0) =
            (if a ≤ k.1 ∧ k.1 < b then f k.succ - f k.castSucc else 0) +
            (if k = ⟨b, by omega⟩ then f k.succ - f k.castSucc else 0) := by
          intro k
          by_cases hk : k = ⟨b, by omega⟩
          · subst hk
            have h1 : a ≤ b ∧ b < b + 1 := ⟨hab0, Nat.lt_succ_self b⟩
            have h2 : ¬ (a ≤ b ∧ b < b) := by omega
            simp [h1, h2]
          · have hne : k.1 ≠ b := fun h => hk (Fin.ext h)
            have hiff : (a ≤ k.1 ∧ k.1 < b + 1) ↔ (a ≤ k.1 ∧ k.1 < b) := by omega
            simp only [if_neg hk, add_zero, hiff]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        rfl
      rw [hsplit, ← hprev]
      ring

private lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : RCLike.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) x x
  simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
  linarith

private lemma norm_sq_finset_sum_of_orthogonal {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hperp : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro i hi
      exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hadd := norm_add_sq (𝕜 := ℂ) (f a) (∑ i ∈ s, f i)
    rw [hperp, map_zero, mul_zero, add_zero] at hadd
    rw [hadd, ih (fun i hi j hj hij =>
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma L2_norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : L2Space Ω μ) :
    ‖f‖ ^ 2 = ∫ ω, ‖(f : Ω → ℂ) ω‖ ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (re_inner_self_eq_norm_sq f).symm
  rw [h1, L2.inner_def]
  have hcomm : RCLike.re (∫ ω, ⟪(f : Ω → ℂ) ω, (f : Ω → ℂ) ω⟫_ℂ ∂μ) =
      ∫ ω, RCLike.re ⟪(f : Ω → ℂ) ω, (f : Ω → ℂ) ω⟫_ℂ ∂μ := by
    simpa using ((RCLike.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm (L2.integrable_inner f f)).symm
  rw [hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact re_inner_self_eq_norm_sq ((f : Ω → ℂ) ω)







private lemma L2_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : L2Space Ω μ) :
    Integrable (fun ω => ‖(f : Ω → ℂ) ω‖ ^ 2) μ := by
  have h := (RCLike.reCLM : ℂ →L[ℝ] ℝ).integrable_comp (L2.integrable_inner f f)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  exact re_inner_self_eq_norm_sq ((f : Ω → ℂ) ω)

private lemma Lp_coeFn_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → L2Space Ω μ) :
    ((∑ i ∈ s, f i : L2Space Ω μ) : Ω → ℂ) =ᵐ[μ] fun ω => ∑ i ∈ s, (f i : Ω → ℂ) ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with ω hω
    simpa using hω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hsum
    simp only [Pi.add_apply] at hadd
    rw [hadd, hsum, Finset.sum_insert ha]

private lemma E_inner_left {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N : ℕ} {B : Fin N → L2Space X ν →L[ℂ] L2Space X ν}
    (D : RotaPathDilation ν N B) (n : Fin (N + 1)) (x y : L2Space D.Ω D.ℙ) :
    ⟪D.E n x, y⟫_ℂ = ⟪x, D.E n y⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (D.E n) = D.E n := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact D.E_selfAdjoint n
  calc ⟪D.E n x, y⟫_ℂ = ⟪ContinuousLinearMap.adjoint (D.E n) x, y⟫_ℂ := by rw [h]
    _ = ⟪x, D.E n y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left (D.E n) y x

private lemma sum_fin_sub_rev {N : ℕ} (g : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (g ⟨N - (k.1 + 1), by omega⟩ - g ⟨N - k.1, by omega⟩) =
      g ⟨0, Nat.zero_lt_succ N⟩ - g ⟨N, Nat.lt_succ_self N⟩ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    have hsub : ∀ k : Fin N,
        g ⟨N + 1 - (k.1 + 1), by omega⟩ - g ⟨N + 1 - k.1, by omega⟩ =
        (fun j : Fin (N + 1) => g j.succ) ⟨N - (k.1 + 1), by omega⟩ -
        (fun j : Fin (N + 1) => g j.succ) ⟨N - k.1, by omega⟩ := by
      intro k
      have hk := k.2
      congr 1 <;> congr 1 <;> exact Fin.ext (by simp; omega)
    simp_rw [hsub]
    rw [ih (fun j : Fin (N + 1) => g j.succ)]
    have hlast1 : (⟨N + 1 - ((Fin.last N).1 + 1), by omega⟩ : Fin (N + 2)) = ⟨0, by omega⟩ :=
      Fin.ext (by simp)
    have hlast2 : (⟨N + 1 - (Fin.last N).1, by omega⟩ : Fin (N + 2)) =
        (⟨0, by omega⟩ : Fin (N + 1)).succ := Fin.ext (by simp)
    have hlast3 : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).succ =
        ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := Fin.ext (by simp)
    rw [hlast1, hlast2, hlast3]
    ring

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using
      Integrable.of_bound (μ := μ)
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (0 : ℝ)) μ)
        (0 : ℝ) (Eventually.of_forall fun _ => by simp)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Direct stopping-time + orthogonality proof of the martingale `L^2` jump bound (`L7404-L7414`):
for any finite reverse `L^2` martingale `(E_n Z)_{n=0}^N` in a Rota path dilation,
`J_2(E_n Z : 0 ≤ n ≤ N) ≤ 2 * ‖Z‖_2`. -/
theorem martingale_jump_l2_direct {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N : ℕ} {B : Fin N → L2Space X ν →L[ℂ] L2Space X ν}
    (D : RotaPathDilation ν N B) (Z : L2Space D.Ω D.ℙ) :
    jumpSeminorm2On D.ℙ
        (fun n ω => if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0)
        (Set.Iic N)
      ≤ 2 * ENNReal.ofReal ‖Z‖ := by
  classical
  let 𝒢 : Fin (N + 1) → MeasurableSpace D.Ω := fun k => D.ℱ ⟨N - k.1, by omega⟩
  have h𝒢_le : ∀ k, 𝒢 k ≤ D.instMeas := fun k => D.ℱ_le ⟨N - k.1, by omega⟩
  have h𝒢_mono : Monotone 𝒢 := fun k l hkl =>
    D.ℱ_antitone (show (⟨N - l.1, by omega⟩ : Fin (N + 1)) ≤ ⟨N - k.1, by omega⟩ by
      change N - l.1 ≤ N - k.1; omega)
  let M : Fin (N + 1) → D.Ω → ℂ := fun k => D.ℙ[(Z : D.Ω → ℂ) | 𝒢 k]
  have hM_sm : ∀ k, StronglyMeasurable[𝒢 k] (M k) := fun _ => stronglyMeasurable_condExp
  have hM_meas : ∀ k, Measurable (M k) := fun k => ((hM_sm k).mono (h𝒢_le k)).measurable
  have hM_ae : ∀ k : Fin (N + 1), M k =ᵐ[D.ℙ] (D.E ⟨N - k.1, by omega⟩ Z : D.Ω → ℂ) :=
    fun k => (D.E_condExp ⟨N - k.1, by omega⟩ Z).symm
  let d : Fin N → L2Space D.Ω D.ℙ := fun k =>
    D.E ⟨N - (k.1 + 1), by omega⟩ Z - D.E ⟨N - k.1, by omega⟩ Z
  let d_fun : Fin N → D.Ω → ℂ := fun k ω => M k.succ ω - M k.castSucc ω
  have hd_ae : ∀ k : Fin N, d_fun k =ᵐ[D.ℙ] (d k : D.Ω → ℂ) := fun k =>
    ((hM_ae k.succ).sub (hM_ae k.castSucc)).trans (Lp.coeFn_sub _ _).symm
  have hd_lp : ∀ k : Fin N, MemLp (d_fun k) 2 D.ℙ := fun k =>
    (Lp.memLp (d k)).ae_eq (hd_ae k).symm
  have hd_sum_le : ∑ k : Fin N, ‖d k‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
    have hstep : ∀ k : Fin N,
        ‖d k‖ ^ 2 = ‖D.E ⟨N - (k.1 + 1), by omega⟩ Z‖ ^ 2 - ‖D.E ⟨N - k.1, by omega⟩ Z‖ ^ 2 := by
      intro k
      let a : Fin (N + 1) := ⟨N - (k.1 + 1), by omega⟩
      let b : Fin (N + 1) := ⟨N - k.1, by omega⟩
      have hab : a ≤ b := by change N - (k.1 + 1) ≤ N - k.1; omega
      have hinner : ⟪D.E a Z, D.E b Z⟫_ℂ = ⟪D.E b Z, D.E b Z⟫_ℂ := by
        have h1 : D.E a (D.E b Z) = D.E b Z := congr_arg (fun T => T Z) (D.E_nested hab).1
        have h2 : D.E b (D.E b Z) = D.E b Z := congr_arg (fun T => T Z) (D.E_idempotent b)
        calc ⟪D.E a Z, D.E b Z⟫_ℂ = ⟪Z, D.E a (D.E b Z)⟫_ℂ := E_inner_left D a Z (D.E b Z)
          _ = ⟪Z, D.E b Z⟫_ℂ := by rw [h1]
          _ = ⟪Z, D.E b (D.E b Z)⟫_ℂ := by rw [h2]
          _ = ⟪D.E b Z, D.E b Z⟫_ℂ := (E_inner_left D b Z (D.E b Z)).symm
      have hsub := norm_sub_sq (𝕜 := ℂ) (D.E a Z) (D.E b Z)
      rw [hinner, re_inner_self_eq_norm_sq] at hsub
      change ‖D.E a Z - D.E b Z‖ ^ 2 = ‖D.E a Z‖ ^ 2 - ‖D.E b Z‖ ^ 2
      linarith
    simp_rw [hstep]
    rw [sum_fin_sub_rev (fun j => ‖D.E j Z‖ ^ 2)]
    have hE0_le : ‖D.E ⟨0, Nat.zero_lt_succ N⟩ Z‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
      have hsub := norm_sub_sq (𝕜 := ℂ) Z (D.E ⟨0, Nat.zero_lt_succ N⟩ Z)
      have hinner : ⟪Z, D.E ⟨0, Nat.zero_lt_succ N⟩ Z⟫_ℂ =
          ⟪D.E ⟨0, Nat.zero_lt_succ N⟩ Z, D.E ⟨0, Nat.zero_lt_succ N⟩ Z⟫_ℂ := by
        have h2 : D.E ⟨0, Nat.zero_lt_succ N⟩ (D.E ⟨0, Nat.zero_lt_succ N⟩ Z) =
            D.E ⟨0, Nat.zero_lt_succ N⟩ Z :=
          congr_arg (fun T => T Z) (D.E_idempotent ⟨0, Nat.zero_lt_succ N⟩)
        calc ⟪Z, D.E ⟨0, Nat.zero_lt_succ N⟩ Z⟫_ℂ
            = ⟪Z, D.E ⟨0, Nat.zero_lt_succ N⟩ (D.E ⟨0, Nat.zero_lt_succ N⟩ Z)⟫_ℂ := by rw [h2]
          _ = ⟪D.E ⟨0, Nat.zero_lt_succ N⟩ Z, D.E ⟨0, Nat.zero_lt_succ N⟩ Z⟫_ℂ :=
              (E_inner_left D ⟨0, Nat.zero_lt_succ N⟩ Z _).symm
      rw [hinner, re_inner_self_eq_norm_sq] at hsub
      have hnn : 0 ≤ ‖Z - D.E ⟨0, Nat.zero_lt_succ N⟩ Z‖ ^ 2 := sq_nonneg _
      linarith
    have hnnN : 0 ≤ ‖D.E ⟨N, Nat.lt_succ_self N⟩ Z‖ ^ 2 := sq_nonneg _
    linarith
  refine iSup₂_le fun lam hlam => ?_
  set ε : ℝ := lam / 2
  have hε : 0 < ε := by positivity
  let τ : ℕ → D.Ω → ℕ := greedyStop M ε
  let A : Fin N → Fin N → Set D.Ω := fun r k => {ω | τ r.1 ω ≤ k.1 ∧ k.1 < τ (r.1 + 1) ω}
  have hA_meas_G : ∀ r k : Fin N, MeasurableSet[𝒢 k.castSucc] (A r k) := by
    intro r k
    have heq : A r k = {ω | τ r.1 ω ≤ k.1} ∩ ({ω | τ (r.1 + 1) ω ≤ k.1})ᶜ := by
      ext ω
      simp only [A, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      omega
    rw [heq]
    exact (greedyStop_measurableSet_le h𝒢_mono hM_sm ε r.1 k.castSucc).inter
      (greedyStop_measurableSet_le h𝒢_mono hM_sm ε (r.1 + 1) k.castSucc).compl
  have hA_meas : ∀ r k : Fin N, MeasurableSet (A r k) := fun r k =>
    h𝒢_le k.castSucc _ (hA_meas_G r k)
  have hA_disj : ∀ (k : Fin N) (r₁ r₂ : Fin N), r₁ ≠ r₂ → Disjoint (A r₁ k) (A r₂ k) := by
    intro k r₁ r₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : τ (r₁.1 + 1) ω ≤ τ r₂.1 ω :=
        greedyStop_mono M ε ω (Nat.succ_le_of_lt (show r₁.1 < r₂.1 from hlt))
      have := h1.2
      have := h2.1
      omega
    · have hle : τ (r₂.1 + 1) ω ≤ τ r₁.1 ω :=
        greedyStop_mono M ε ω (Nat.succ_le_of_lt (show r₂.1 < r₁.1 from hlt))
      have := h2.2
      have := h1.1
      omega
  let X_rk : Fin N → Fin N → D.Ω → ℂ := fun r k => (A r k).indicator (d_fun k)
  have hX_lp : ∀ r k : Fin N, MemLp (X_rk r k) 2 D.ℙ := fun r k =>
    (hd_lp k).indicator (hA_meas r k).nullMeasurableSet
  let x_rk : Fin N → Fin N → L2Space D.Ω D.ℙ := fun r k => (hX_lp r k).toLp (X_rk r k)
  have hX_orth : ∀ (r k₁ k₂ : Fin N), k₁ ≠ k₂ → ⟪x_rk r k₁, x_rk r k₂⟫_ℂ = 0 := by
    have hlt_case : ∀ (r k₁ k₂ : Fin N), k₁ < k₂ → ⟪x_rk r k₁, x_rk r k₂⟫_ℂ = 0 := by
      intro r k₁ k₂ hlt
      let h : D.Ω → ℂ := (A r k₂).indicator (X_rk r k₁)
      have hh_sm : StronglyMeasurable[𝒢 k₂.castSucc] h := by
        have hdk1_sm : StronglyMeasurable[𝒢 k₁.succ] (d_fun k₁) :=
          (hM_sm k₁.succ).sub ((hM_sm k₁.castSucc).mono
            (h𝒢_mono (show k₁.castSucc ≤ k₁.succ by change k₁.1 ≤ k₁.1 + 1; omega)))
        have hA1_sm : MeasurableSet[𝒢 k₁.succ] (A r k₁) :=
          h𝒢_mono (show k₁.castSucc ≤ k₁.succ by change k₁.1 ≤ k₁.1 + 1; omega) _ (hA_meas_G r k₁)
        have hX1_sm : StronglyMeasurable[𝒢 k₁.succ] (X_rk r k₁) := hdk1_sm.indicator hA1_sm
        have hX1_sm2 : StronglyMeasurable[𝒢 k₂.castSucc] (X_rk r k₁) :=
          hX1_sm.mono (h𝒢_mono (show k₁.succ ≤ k₂.castSucc by
            change k₁.1 + 1 ≤ k₂.1
            exact Nat.succ_le_of_lt (show k₁.1 < k₂.1 from hlt)))
        exact hX1_sm2.indicator (hA_meas_G r k₂)
      have hh_lp : MemLp h 2 D.ℙ := (hX_lp r k₁).indicator (hA_meas r k₂).nullMeasurableSet
      let h_L2 : L2Space D.Ω D.ℙ := hh_lp.toLp h
      have hE_fix : D.E ⟨N - k₂.1, by omega⟩ h_L2 = h_L2 := by
        apply Lp.ext
        have h1 : (D.E ⟨N - k₂.1, by omega⟩ h_L2 : D.Ω → ℂ) =ᵐ[D.ℙ]
            D.ℙ[(h_L2 : D.Ω → ℂ) | 𝒢 k₂.castSucc] := D.E_condExp ⟨N - k₂.1, by omega⟩ h_L2
        have h2 : D.ℙ[(h_L2 : D.Ω → ℂ) | 𝒢 k₂.castSucc] =ᵐ[D.ℙ] D.ℙ[h | 𝒢 k₂.castSucc] :=
          condExp_congr_ae (hh_lp.coeFn_toLp)
        have h3 : D.ℙ[h | 𝒢 k₂.castSucc] = h :=
          condExp_of_stronglyMeasurable (h𝒢_le k₂.castSucc) hh_sm (hh_lp.integrable one_le_two)
        rw [h3] at h2
        exact (h1.trans h2).trans (hh_lp.coeFn_toLp).symm
      have hinner_eq : ⟪x_rk r k₁, x_rk r k₂⟫_ℂ = ⟪h_L2, d k₂⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hX_lp r k₁).coeFn_toLp, (hX_lp r k₂).coeFn_toLp,
          hh_lp.coeFn_toLp, hd_ae k₂] with ω h1 h2 h3 h4
        rw [h1, h2, h3, ← h4]
        by_cases hω : ω ∈ A r k₂
        · simp [h, X_rk, hω]
        · simp [h, X_rk, hω]
      rw [hinner_eq, ← hE_fix, E_inner_left]
      have hzero : D.E ⟨N - k₂.1, by omega⟩ (d k₂) = 0 := by
        simp only [d, map_sub]
        have hle : (⟨N - (k₂.1 + 1), by omega⟩ : Fin (N + 1)) ≤ ⟨N - k₂.1, by omega⟩ := by
          change N - (k₂.1 + 1) ≤ N - k₂.1; omega
        have h1 : D.E ⟨N - k₂.1, by omega⟩ (D.E ⟨N - (k₂.1 + 1), by omega⟩ Z) =
            D.E ⟨N - k₂.1, by omega⟩ Z := congr_arg (fun T => T Z) (D.E_nested hle).2
        have h2 : D.E ⟨N - k₂.1, by omega⟩ (D.E ⟨N - k₂.1, by omega⟩ Z) =
            D.E ⟨N - k₂.1, by omega⟩ Z := congr_arg (fun T => T Z) (D.E_idempotent _)
        rw [h1, h2, sub_self]
      rw [hzero, inner_zero_right]
    intro r k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_case r k₁ k₂ hlt
    · exact inner_eq_zero_symm.mp (hlt_case r k₂ k₁ hlt)
  let Δ : Fin N → D.Ω → ℂ := fun r ω =>
    M ⟨τ (r.1 + 1) ω, Nat.lt_succ_of_le (greedyStop_le M ε (r.1 + 1) ω)⟩ ω -
      M ⟨τ r.1 ω, Nat.lt_succ_of_le (greedyStop_le M ε r.1 ω)⟩ ω
  have hΔ_eq : ∀ r : Fin N, ∀ ω : D.Ω, Δ r ω = ∑ k : Fin N, X_rk r k ω := by
    intro r ω
    have hmono := greedyStop_mono M ε ω (Nat.le_succ r.1)
    have hle := greedyStop_le M ε (r.1 + 1) ω
    have htele := fin_sub_eq_sum_ite (fun k => M k ω) hmono hle
    simpa only [Δ, X_rk, A, d_fun, Set.indicator_apply, Set.mem_setOf_eq] using htele
  have hΔ_ae : ∀ r : Fin N, ((∑ k : Fin N, x_rk r k : L2Space D.Ω D.ℙ) : D.Ω → ℂ) =ᵐ[D.ℙ] Δ r := by
    intro r
    have h1 := Lp_coeFn_finset_sum Finset.univ (fun k : Fin N => x_rk r k)
    have h2 : ∀ᵐ ω ∂D.ℙ, ∀ k : Fin N, (x_rk r k : D.Ω → ℂ) ω = X_rk r k ω :=
      ae_all_iff.mpr fun k => (hX_lp r k).coeFn_toLp
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, hΔ_eq r ω]
    exact Finset.sum_congr rfl fun k _ => hω2 k
  have hΔ_int : ∀ r : Fin N, Integrable (fun ω => ‖Δ r ω‖ ^ 2) D.ℙ := fun r =>
    (L2_integrable_norm_sq (∑ k : Fin N, x_rk r k)).congr
      (by filter_upwards [hΔ_ae r] with ω hω; rw [hω])
  have hΔ_sum_le : ∑ r : Fin N, ∫ ω, ‖Δ r ω‖ ^ 2 ∂D.ℙ ≤ ‖Z‖ ^ 2 := by
    have h1 : ∀ r : Fin N, ∫ ω, ‖Δ r ω‖ ^ 2 ∂D.ℙ = ∑ k : Fin N, ‖x_rk r k‖ ^ 2 := by
      intro r
      have heq : ∫ ω, ‖Δ r ω‖ ^ 2 ∂D.ℙ = ‖∑ k : Fin N, x_rk r k‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral]
        exact integral_congr_ae (by filter_upwards [hΔ_ae r] with ω hω; rw [hω])
      rw [heq, norm_sq_finset_sum_of_orthogonal Finset.univ (fun k => x_rk r k)
        (fun k₁ _ k₂ _ hne => hX_orth r k₁ k₂ hne)]
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ k : Fin N, ∑ r : Fin N, ‖x_rk r k‖ ^ 2
        ≤ ∑ k : Fin N, ‖d k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hxr_int : ∀ r : Fin N, Integrable (fun ω => ‖X_rk r k ω‖ ^ 2) D.ℙ := fun r =>
            (L2_integrable_norm_sq (x_rk r k)).congr
              (by filter_upwards [(hX_lp r k).coeFn_toLp] with ω hω; rw [hω])
          have hdk_int : Integrable (fun ω => ‖d_fun k ω‖ ^ 2) D.ℙ :=
            (L2_integrable_norm_sq (d k)).congr
              (by filter_upwards [hd_ae k] with ω hω; rw [hω])
          have hlhs : ∑ r : Fin N, ‖x_rk r k‖ ^ 2 = ∫ ω, ∑ r : Fin N, ‖X_rk r k ω‖ ^ 2 ∂D.ℙ := by
            rw [integral_finset_sum' Finset.univ (fun r _ => hxr_int r)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [L2_norm_sq_eq_integral]
            exact integral_congr_ae (by filter_upwards [(hX_lp r k).coeFn_toLp] with ω hω; rw [hω])
          have hrhs : ‖d k‖ ^ 2 = ∫ ω, ‖d_fun k ω‖ ^ 2 ∂D.ℙ := by
            rw [L2_norm_sq_eq_integral]
            exact integral_congr_ae (by filter_upwards [hd_ae k] with ω hω; rw [hω])
          rw [hlhs, hrhs]
          refine integral_mono (integrable_finset_sum' Finset.univ fun r _ => hxr_int r) hdk_int
            fun ω => ?_
          by_cases hex : ∃ r₀ : Fin N, ω ∈ A r₀ k
          · rcases hex with ⟨r₀, hr₀⟩
            have hsingle : ∑ r : Fin N, ‖X_rk r k ω‖ ^ 2 = ‖X_rk r₀ k ω‖ ^ 2 := by
              refine Finset.sum_eq_single r₀ (fun r _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
              have hnot : ω ∉ A r k := Set.disjoint_left.mp (hA_disj k r₀ r hne.symm) hr₀
              simp [X_rk, hnot]
            rw [hsingle]
            simp [X_rk, hr₀]
          · push_neg at hex
            have hzero : ∑ r : Fin N, ‖X_rk r k ω‖ ^ 2 = 0 :=
              Finset.sum_eq_zero fun r _ => by simp [X_rk, hex r]
            rw [hzero]
            exact sq_nonneg _
      _ ≤ ‖Z‖ ^ 2 := hd_sum_le
  let K : D.Ω → ℕ := fun ω => (Finset.univ.filter (fun r : Fin N => ε < ‖Δ r ω‖)).card
  have hM_stop_meas : ∀ r : ℕ, Measurable (fun ω =>
      M ⟨τ r ω, Nat.lt_succ_of_le (greedyStop_le M ε r ω)⟩ ω) := by
    intro r
    have heq : (fun ω => M ⟨τ r ω, Nat.lt_succ_of_le (greedyStop_le M ε r ω)⟩ ω) =
        fun ω => ∑ k : Fin (N + 1), if τ r ω = k.1 then M k ω else 0 := by
      ext ω
      symm
      let k₀ : Fin (N + 1) := ⟨τ r ω, Nat.lt_succ_of_le (greedyStop_le M ε r ω)⟩
      refine (Finset.sum_eq_single k₀ ?_ ?_).trans (by simp [k₀])
      · intro k _ hne
        have hne1 : τ r ω ≠ k.1 := fun h => hne (Fin.ext h.symm)
        simp [hne1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [heq]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact Measurable.ite (h𝒢_le k _ (greedyStop_measurableSet_eq h𝒢_mono hM_sm ε r k))
      (hM_meas k) measurable_const
  have hΔ_meas : ∀ r : Fin N, Measurable (Δ r) := fun r =>
    (hM_stop_meas (r.1 + 1)).sub (hM_stop_meas r.1)
  have hK_meas : Measurable (fun ω => (K ω : ℝ)) := by
    have heq : (fun ω => (K ω : ℝ)) =
        fun ω => ∑ r : Fin N, if ε < ‖Δ r ω‖ then (1 : ℝ) else 0 := by
      ext ω
      simp only [K, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [heq]
    exact Finset.measurable_sum _ fun r _ =>
      Measurable.ite (measurableSet_lt measurable_const (hΔ_meas r).norm)
        measurable_const measurable_const
  have hK_int : Integrable (fun ω => (K ω : ℝ)) D.ℙ := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (N : ℝ) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hKle : K ω ≤ N := by
      calc K ω ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
        _ = N := Finset.card_fin N
    exact_mod_cast hKle
  have hK_bound : ε ^ 2 * ∫ ω, (K ω : ℝ) ∂D.ℙ ≤ ‖Z‖ ^ 2 := by
    have hpt : ∀ ω : D.Ω, ε ^ 2 * (K ω : ℝ) ≤ ∑ r : Fin N, ‖Δ r ω‖ ^ 2 := by
      intro ω
      calc ε ^ 2 * (K ω : ℝ)
          = ∑ _r ∈ Finset.univ.filter (fun r : Fin N => ε < ‖Δ r ω‖), ε ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin N => ε < ‖Δ r ω‖), ‖Δ r ω‖ ^ 2 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hlt : ε < ‖Δ r ω‖ := (Finset.mem_filter.mp hr).2
            nlinarith [norm_nonneg (Δ r ω)]
        _ ≤ ∑ r : Fin N, ‖Δ r ω‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    calc ε ^ 2 * ∫ ω, (K ω : ℝ) ∂D.ℙ
        = ∫ ω, ε ^ 2 * (K ω : ℝ) ∂D.ℙ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, ∑ r : Fin N, ‖Δ r ω‖ ^ 2 ∂D.ℙ :=
          integral_mono (hK_int.const_mul _)
            (integrable_finset_sum' Finset.univ fun r _ => hΔ_int r) hpt
      _ = ∑ r : Fin N, ∫ ω, ‖Δ r ω‖ ^ 2 ∂D.ℙ :=
          integral_finset_sum' Finset.univ fun r _ => hΔ_int r
      _ ≤ ‖Z‖ ^ 2 := hΔ_sum_le
  have hae_rev : ∀ᵐ ω ∂D.ℙ,
      jumpCountOn (fun n => if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0)
          (Set.Iic N) lam ≤ (K ω : ℕ∞) := by
    have hall : ∀ᵐ ω ∂D.ℙ, ∀ k : Fin (N + 1), M k ω = (D.E ⟨N - k.1, by omega⟩ Z : D.Ω → ℂ) ω :=
      ae_all_iff.mpr hM_ae
    filter_upwards [hall] with ω hω
    have hrev_eq : jumpCountOn
        (fun n => if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0)
        (Set.Iic N) lam =
        jumpCountOn (fun k => if hk : k ≤ N then M ⟨k, Nat.lt_succ_of_le hk⟩ ω else 0)
        (Set.Iic N) lam := by
      refine jumpCountOn_rev _ _ (fun n hn => ?_) lam
      have hn' : N - n ≤ N := by omega
      simp only [dif_pos hn, dif_pos hn']
      have h1 := hω ⟨N - n, Nat.lt_succ_of_le hn'⟩
      have hfin : (⟨N - (N - n), by omega⟩ : Fin (N + 1)) = ⟨n, Nat.lt_succ_of_le hn⟩ :=
        Fin.ext (Nat.sub_sub_self hn)
      rw [hfin] at h1
      exact h1.symm
    rw [hrev_eq]
    exact jumpCount_le_greedy_card M hlam ω
  have hlint_le :
      ∫⁻ ω, ((jumpCountOn (fun n => if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0)
          (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) ∂D.ℙ ≤
        ENNReal.ofReal (∫ ω, (K ω : ℝ) ∂D.ℙ) := by
    calc ∫⁻ ω, ((jumpCountOn (fun n => if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0)
            (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) ∂D.ℙ
        ≤ ∫⁻ ω, (K ω : ℝ≥0∞) ∂D.ℙ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_rev] with ω hω
          simpa using enat_cast_mono hω
      _ = ∫⁻ ω, ENNReal.ofReal (K ω : ℝ) ∂D.ℙ := by
          simp_rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (∫ ω, (K ω : ℝ) ∂D.ℙ) :=
          (ofReal_integral_eq_lintegral_ofReal hK_int
            (Eventually.of_forall fun ω => Nat.cast_nonneg (K ω))).symm
  have hEK_nn : 0 ≤ ∫ ω, (K ω : ℝ) ∂D.ℙ :=
    integral_nonneg fun ω => Nat.cast_nonneg (K ω)
  have hsqrt_le : lam * Real.sqrt (∫ ω, (K ω : ℝ) ∂D.ℙ) ≤ 2 * ‖Z‖ := by
    have hsq_le : (lam * Real.sqrt (∫ ω, (K ω : ℝ) ∂D.ℙ)) ^ 2 ≤ (2 * ‖Z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hEK_nn]
      have hε_eq : lam ^ 2 = 4 * ε ^ 2 := by simp only [ε]; ring
      rw [hε_eq]
      nlinarith
    have h1 : 0 ≤ lam * Real.sqrt (∫ ω, (K ω : ℝ) ∂D.ℙ) := by positivity
    have h2 : 0 ≤ 2 * ‖Z‖ := by positivity
    nlinarith
  calc ENNReal.ofReal lam *
        (∫⁻ ω, ((jumpCountOn (fun n => if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0)
            (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) ∂D.ℙ) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal lam * (ENNReal.ofReal (∫ ω, (K ω : ℝ) ∂D.ℙ)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (lam * Real.sqrt (∫ ω, (K ω : ℝ) ∂D.ℙ)) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_mul hlam.le,
          ENNReal.ofReal_rpow_of_nonneg hEK_nn (by norm_num)]
    _ ≤ ENNReal.ofReal (2 * ‖Z‖) := ENNReal.ofReal_le_ofReal hsqrt_le
    _ = 2 * ENNReal.ofReal ‖Z‖ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
          simp only [Nat.cast_ofNat]
        rw [h2eq]

/-! ### Private helpers for passing to infinite horizon and combining Theorems 1–4 -/

private lemma jumpCountOn_congr_shift {E : Type*} [NormedAddCommGroup E] {S : Set ℕ}
    {u w : ℕ → E} (c : E) (h : ∀ n ∈ S, u n = c + w n) (lam : ℝ) :
    jumpCountOn u S lam = jumpCountOn w S lam := by
  have hdir : ∀ (a b : ℕ → E) (d : E), (∀ n ∈ S, a n = d + b n) →
      jumpCountOn a S lam ≤ jumpCountOn b S lam := by
    intro a b d hab
    refine iSup₂_le fun m ⟨ch⟩ => ?_
    refine le_iSup₂_of_le m ⟨{
      left := ch.left
      right := ch.right
      left_mem := ch.left_mem
      right_mem := ch.right_mem
      lt_pair := ch.lt_pair
      ordered := ch.ordered
      large := fun j => by
        have hbig := ch.large j
        rw [hab _ (ch.right_mem j), hab _ (ch.left_mem j), add_sub_add_left_eq_sub] at hbig
        exact hbig
    }⟩ le_rfl
  apply le_antisymm
  · exact hdir u w c h
  · exact hdir w u (-c) fun n hn => by rw [h n hn, neg_add_cancel_left]

private lemma jumpSeminorm2On_congr_ae_shift {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {N : ℕ} {v w : ℕ → X → ℂ} (c : X → ℂ)
    (h : ∀ n ≤ N, (fun x => v n x) =ᵐ[ν] (fun x => c x + w n x)) :
    jumpSeminorm2On ν v (Set.Iic N) = jumpSeminorm2On ν w (Set.Iic N) := by
  have hae : ∀ᵐ x ∂ν, ∀ n : Fin (N + 1), v n.1 x = c x + w n.1 x :=
    ae_all_iff.mpr fun n => h n.1 (Nat.le_of_lt_succ n.2)
  unfold jumpSeminorm2On
  refine iSup_congr fun lam => iSup_congr fun _ => ?_
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  have heq : jumpCountOn (fun n => v n x) (Set.Iic N) lam =
      jumpCountOn (fun n => w n x) (Set.Iic N) lam :=
    jumpCountOn_congr_shift (c x) (fun n hn => hx ⟨n, Nat.lt_succ_of_le hn⟩) lam
  rw [heq]

private lemma jumpDualSeminorm_congr_ae {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {N : ℕ} {v w : ℕ → X → ℂ} (h : ∀ n ≤ N, (fun x => v n x) =ᵐ[ν] (fun x => w n x)) :
    jumpDualSeminorm ν N v = jumpDualSeminorm ν N w := by
  have hae : ∀ᵐ x ∂ν, ∀ n : Fin (N + 1), v n.1 x = w n.1 x :=
    ae_all_iff.mpr fun n => h n.1 (Nat.le_of_lt_succ n.2)
  unfold jumpDualSeminorm
  refine iSup_congr fun I => iSup_congr fun _ => ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  refine Finset.sum_congr rfl fun p hp => ?_
  have hval := I.valid x p hp
  have h1 := hx ⟨p.1, Nat.lt_succ_of_le (le_trans (le_of_lt hval.1) hval.2)⟩
  have h2 := hx ⟨p.2, Nat.lt_succ_of_le hval.2⟩
  rw [h1, h2]

private lemma jumpCountOn_univ_toENNReal_eq_iSup {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (lam : ℝ) :
    ((jumpCountOn u Set.univ lam : ℕ∞) : ℝ≥0∞) =
      ⨆ N : ℕ, ((jumpCountOn u (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) := by
  apply le_antisymm
  · cases htop : jumpCountOn u Set.univ lam with
    | top =>
      have htop_cast : ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ := by simp
      rw [htop_cast]
      by_contra hlt
      push_neg at hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (⨆ N : ℕ, ((jumpCountOn u (Set.Iic N) lam : ℕ∞) : ℝ≥0∞)).toReal
      have hk_gt : (⨆ N : ℕ, ((jumpCountOn u (Set.Iic N) lam : ℕ∞) : ℝ≥0∞)) < (k : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hk)).mpr hk
      have hex : ∃ m : ℕ, k ≤ m ∧ Nonempty (JumpChain u Set.univ lam m) := by
        by_contra hno
        have hle : jumpCountOn u Set.univ lam ≤ (k : ℕ∞) := by
          refine iSup₂_le fun m hm => ?_
          exact_mod_cast le_of_lt (lt_of_not_ge fun hkm => hno ⟨m, hkm, hm⟩)
        rw [htop] at hle
        simp at hle
      rcases hex with ⟨m, hkm, ⟨c⟩⟩
      let N : ℕ := Finset.univ.sup c.right
      have hneN : Nonempty (JumpChain u (Set.Iic N) lam m) := ⟨{
        left := c.left
        right := c.right
        left_mem := fun j =>
          le_trans (le_of_lt (c.lt_pair j)) (Finset.le_sup (f := c.right) (Finset.mem_univ j))
        right_mem := fun j => Finset.le_sup (f := c.right) (Finset.mem_univ j)
        lt_pair := c.lt_pair
        ordered := c.ordered
        large := c.large
      }⟩
      have hleN : (k : ℕ∞) ≤ jumpCountOn u (Set.Iic N) lam :=
        le_trans (by exact_mod_cast hkm) (le_iSup₂_of_le m hneN le_rfl)
      have hle_sup : (k : ℝ≥0∞) ≤ ⨆ N : ℕ, ((jumpCountOn u (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) :=
        le_trans (by simpa using enat_cast_mono hleN) (le_iSup (fun N : ℕ => ((jumpCountOn u (Set.Iic N) lam : ℕ∞) : ℝ≥0∞)) N)
      exact not_lt_of_ge hle_sup hk_gt
    | coe k =>
      have hcoe_cast : ((k : ℕ∞) : ℝ≥0∞) = (k : ℝ≥0∞) := by simp
      rw [hcoe_cast]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hex : ∃ m : ℕ, k ≤ m ∧ Nonempty (JumpChain u Set.univ lam m) := by
          by_contra hno
          have hle : jumpCountOn u Set.univ lam ≤ ((k - 1 : ℕ) : ℕ∞) := by
            refine iSup₂_le fun m hm => ?_
            have hlt : m < k := lt_of_not_ge fun hkm => hno ⟨m, hkm, hm⟩
            exact_mod_cast Nat.le_sub_one_of_lt hlt
          rw [htop] at hle
          have hle' : k ≤ k - 1 := by exact_mod_cast hle
          omega
        rcases hex with ⟨m, hkm, ⟨c⟩⟩
        let N : ℕ := Finset.univ.sup c.right
        have hneN : Nonempty (JumpChain u (Set.Iic N) lam m) := ⟨{
          left := c.left
          right := c.right
          left_mem := fun j =>
            le_trans (le_of_lt (c.lt_pair j)) (Finset.le_sup (f := c.right) (Finset.mem_univ j))
          right_mem := fun j => Finset.le_sup (f := c.right) (Finset.mem_univ j)
          lt_pair := c.lt_pair
          ordered := c.ordered
          large := c.large
        }⟩
        have hleN : (k : ℕ∞) ≤ jumpCountOn u (Set.Iic N) lam :=
          le_trans (by exact_mod_cast hkm) (le_iSup₂_of_le m hneN le_rfl)
        exact le_trans (by simpa using enat_cast_mono hleN)
          (le_iSup (fun N : ℕ => ((jumpCountOn u (Set.Iic N) lam : ℕ∞) : ℝ≥0∞)) N)
  · refine iSup_le fun N => ?_
    have hle : jumpCountOn u (Set.Iic N) lam ≤ jumpCountOn u Set.univ lam := by
      refine iSup₂_le fun m ⟨c⟩ => ?_
      refine le_iSup₂_of_le m ⟨{
        left := c.left
        right := c.right
        left_mem := fun _ => Set.mem_univ _
        right_mem := fun _ => Set.mem_univ _
        lt_pair := c.lt_pair
        ordered := c.ordered
        large := c.large
      }⟩ le_rfl
    exact enat_cast_mono hle

private lemma jumpSeminorm2_of_finite_representation {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] (P : ℕ → L2Space X ν) (f : L2Space X ν)
    {M : ℝ} (hM : 0 ≤ M)
    (hrep : ∀ N : ℕ, ∃ (B : Fin N → MarkovOp ν)
      (D : RotaPathDilation ν N (fun j => (B j).op))
      (Z : L2Space D.Ω D.ℙ),
      ‖Z‖ ≤ M ∧
      ∀ n : Fin (N + 1),
        P n.1 = f - ContinuousLinearMap.adjoint D.J Z + ContinuousLinearMap.adjoint D.J (D.E n Z)) :
    jumpSeminorm2 ν (fun n x => (P n : X → ℂ) x) ≤ ENNReal.ofReal (4 * M) := by
  classical
  have hfin : ∀ N : ℕ,
      jumpSeminorm2On ν (fun n x => (P n : X → ℂ) x) (Set.Iic N) ≤ ENNReal.ofReal (4 * M) := by
    intro N
    obtain ⟨B, D, Z, hZ, hP⟩ := hrep N
    let vJ : ℕ → X → ℂ := fun n x =>
      if h : n ≤ N then
        (ContinuousLinearMap.adjoint D.J (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z) : X → ℂ) x
      else 0
    let vJ_mk : ℕ → X → ℂ := fun n =>
      if h : n ≤ N then
        (Lp.aestronglyMeasurable
          (ContinuousLinearMap.adjoint D.J (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z))).mk _
      else 0
    let vE : ℕ → D.Ω → ℂ := fun n ω =>
      if h : n ≤ N then (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z : D.Ω → ℂ) ω else 0
    let vE_mk : ℕ → D.Ω → ℂ := fun n =>
      if h : n ≤ N then (Lp.aestronglyMeasurable (D.E ⟨n, Nat.lt_succ_of_le h⟩ Z)).mk _ else 0
    have hvJ_meas : ∀ n ≤ N, Measurable (vJ_mk n) := by
      intro n hn
      simp only [vJ_mk, dif_pos hn]
      exact (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
    have hvJ_ae : ∀ n ≤ N, (fun x => vJ n x) =ᵐ[ν] (fun x => vJ_mk n x) := by
      intro n hn
      simp only [vJ, vJ_mk, dif_pos hn]
      exact (Lp.aestronglyMeasurable _).ae_eq_mk
    have hvE_meas : ∀ n ≤ N, Measurable (vE_mk n) := by
      intro n hn
      simp only [vE_mk, dif_pos hn]
      exact (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
    have hvE_ae : ∀ n ≤ N, (fun ω => vE n ω) =ᵐ[D.ℙ] (fun ω => vE_mk n ω) := by
      intro n hn
      simp only [vE, vE_mk, dif_pos hn]
      exact (Lp.aestronglyMeasurable _).ae_eq_mk
    have hshift : ∀ n ≤ N,
        (fun x => (P n : X → ℂ) x) =ᵐ[ν]
        (fun x => ((f - ContinuousLinearMap.adjoint D.J Z : L2Space X ν) : X → ℂ) x + vJ_mk n x) := by
      intro n hn
      have hPn := hP ⟨n, Nat.lt_succ_of_le hn⟩
      filter_upwards [Lp.coeFn_add (f - ContinuousLinearMap.adjoint D.J Z)
        (ContinuousLinearMap.adjoint D.J (D.E ⟨n, Nat.lt_succ_of_le hn⟩ Z)),
        hvJ_ae n hn] with x hadd hmk
      rw [hPn, hadd]
      simp only [Pi.add_apply, vJ, dif_pos hn] at hmk ⊢
      rw [hmk]
    calc jumpSeminorm2On ν (fun n x => (P n : X → ℂ) x) (Set.Iic N)
        = jumpSeminorm2On ν vJ_mk (Set.Iic N) :=
          jumpSeminorm2On_congr_ae_shift ν _ hshift
      _ ≤ jumpDualSeminorm ν N vJ_mk :=
          jumpSeminorm2_le_dual ν N vJ_mk hvJ_meas
      _ = jumpDualSeminorm ν N vJ :=
          jumpDualSeminorm_congr_ae ν (fun n hn => (hvJ_ae n hn).symm)
      _ ≤ jumpDualSeminorm D.ℙ N vE :=
          dual_condExp_le D (fun n => D.E n Z)
      _ = jumpDualSeminorm D.ℙ N vE_mk :=
          jumpDualSeminorm_congr_ae D.ℙ hvE_ae
      _ ≤ 2 * jumpSeminorm2On D.ℙ vE_mk (Set.Iic N) :=
          dual_le_two_jumpSeminorm2 D.ℙ N vE_mk hvE_meas
      _ = 2 * jumpSeminorm2On D.ℙ vE (Set.Iic N) := by
          congr 1
          exact jumpSeminorm2On_congr_ae_shift D.ℙ 0 (fun n hn => by
            filter_upwards [(hvE_ae n hn).symm] with ω hω
            simp [hω])
      _ ≤ 2 * (2 * ENNReal.ofReal ‖Z‖) := by
          gcongr
          exact martingale_jump_l2_direct D Z
      _ ≤ ENNReal.ofReal (4 * M) := by
          have h4 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
            norm_num
          calc (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) * ENNReal.ofReal ‖Z‖)
              = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)) * ENNReal.ofReal ‖Z‖ := (mul_assoc _ _ _).symm
            _ = ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal ‖Z‖ := by rw [h4]
            _ = ENNReal.ofReal (4 * ‖Z‖) := (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)).symm
            _ ≤ ENNReal.ofReal (4 * M) := ENNReal.ofReal_le_ofReal (by linarith)
  let P_mk : ℕ → X → ℂ := fun n => (Lp.aestronglyMeasurable (P n)).mk (P n)
  have hP_mk_meas : ∀ n, Measurable (P_mk n) := fun n =>
    (Lp.aestronglyMeasurable (P n)).stronglyMeasurable_mk.measurable
  have hP_mk_ae : ∀ n, (fun x => (P n : X → ℂ) x) =ᵐ[ν] P_mk n := fun n =>
    (Lp.aestronglyMeasurable (P n)).ae_eq_mk
  have hP_all_ae : ∀ᵐ x ∂ν, ∀ n : ℕ, (P n : X → ℂ) x = P_mk n x := ae_all_iff.mpr hP_mk_ae
  unfold jumpSeminorm2 jumpSeminorm2On
  refine iSup₂_le fun lam hlam => ?_
  have hcongr_univ :
      ∫⁻ x, ((jumpCountOn (fun n => (P n : X → ℂ) x) Set.univ lam : ℕ∞) : ℝ≥0∞) ∂ν =
      ∫⁻ x, ((jumpCountOn (fun n => P_mk n x) Set.univ lam : ℕ∞) : ℝ≥0∞) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hP_all_ae] with x hx
    have hfun : (fun n => (P n : X → ℂ) x) = (fun n => P_mk n x) := funext hx
    rw [hfun]
  rw [hcongr_univ]
  let g : ℕ → X → ℝ≥0∞ := fun N x =>
    ((jumpCountOn (fun n => P_mk n x) (Set.Iic N) lam : ℕ∞) : ℝ≥0∞)
  have hg_meas : ∀ N, Measurable (g N) := fun N => by
    let I : MeasIntervalFamily X N := optimalFamily (N := N) (fun n _ => hP_mk_meas n) lam
    have heq : g N = fun x => ((I.pairs x).card : ℝ≥0∞) := by
      ext x
      have hcard := optimalFamily_card_eq_jumpCountOn (N := N) (fun n _ => hP_mk_meas n) lam x
      simp only [g, I, hcard]
      simp
    rw [heq]
    exact measurable_family_card I
  have hg_mono : Monotone g := fun N1 N2 hle x => by
    refine enat_cast_mono ?_
    refine iSup₂_le fun m ⟨c⟩ => ?_
    refine le_iSup₂_of_le m ⟨{
      left := c.left
      right := c.right
      left_mem := fun j => le_trans (c.left_mem j) hle
      right_mem := fun j => le_trans (c.right_mem j) hle
      lt_pair := c.lt_pair
      ordered := c.ordered
      large := c.large
    }⟩ le_rfl
  have hg_iSup :
      (fun x => ((jumpCountOn (fun n => P_mk n x) Set.univ lam : ℕ∞) : ℝ≥0∞)) =
      fun x => ⨆ N : ℕ, g N x := by
    ext x
    exact jumpCountOn_univ_toENNReal_eq_iSup (fun n => P_mk n x) lam
  rw [hg_iSup, lintegral_iSup hg_meas hg_mono]
  have hbound_N : ∀ N : ℕ, ∫⁻ x, g N x ∂ν ≤ (ENNReal.ofReal (4 * M / lam)) ^ 2 := by
    intro N
    have hcongr_N :
        ∫⁻ x, g N x ∂ν =
        ∫⁻ x, ((jumpCountOn (fun n => (P n : X → ℂ) x) (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hP_all_ae] with x hx
      have hfun : (fun n => (P n : X → ℂ) x) = (fun n => P_mk n x) := funext hx
      simp [g, hfun]
    rw [hcongr_N]
    have hN := le_trans (le_iSup₂_of_le lam hlam le_rfl) (hfin N)
    have hlam_pos : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
    have hlam_top : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
    have hhalf :
        (∫⁻ x, ((jumpCountOn (fun n => (P n : X → ℂ) x) (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) ∂ν) ^
            (1 / 2 : ℝ) ≤
          ENNReal.ofReal (4 * M / lam) := by
      rw [ENNReal.ofReal_div_of_pos hlam]
      rw [ENNReal.le_div_iff_mul_le (Or.inl hlam_pos) (Or.inl hlam_top), mul_comm]
      exact hN
    calc ∫⁻ x, ((jumpCountOn (fun n => (P n : X → ℂ) x) (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) ∂ν
        = ((∫⁻ x, ((jumpCountOn (fun n => (P n : X → ℂ) x) (Set.Iic N) lam : ℕ∞) : ℝ≥0∞) ∂ν) ^
            (1 / 2 : ℝ)) ^ 2 := (ennreal_rpow_half_sq _).symm
      _ ≤ (ENNReal.ofReal (4 * M / lam)) ^ 2 := by gcongr
  have hsup_le : (⨆ N : ℕ, ∫⁻ x, g N x ∂ν) ≤ (ENNReal.ofReal (4 * M / lam)) ^ 2 :=
    iSup_le hbound_N
  calc ENNReal.ofReal lam * (⨆ N : ℕ, ∫⁻ x, g N x ∂ν) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal lam * ((ENNReal.ofReal (4 * M / lam)) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal lam * ENNReal.ofReal (4 * M / lam) := by rw [ennreal_sq_rpow_half]
    _ = ENNReal.ofReal (lam * (4 * M / lam)) := (ENNReal.ofReal_mul hlam.le).symm
    _ = ENNReal.ofReal (4 * M) := by
        congr 1
        field_simp




























































































































































/-- **Theorem (`CT:Theorem 7`, reversible case):**
`J_2(P_n f : n ≥ 0) ≤ (16 / δ) * ‖f‖_2`. -/
theorem ct_theorem_7_reversible {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν)
    (A : ℕ → MarkovOp ν) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hspec : ∀ j, SpectrumInIcc (A j).op δ)
    (f : L2Space X ν) :
    jumpSeminorm2 ν (fun n x => (opProd (fun j => (A j).op) n f : X → ℂ) x)
      ≤ ENNReal.ofReal ((16 / δ) * ‖f‖) := by
  have h := jumpSeminorm2_of_finite_representation (fun n => opProd (fun j => (A j).op) n f) f
    (M := (4 / δ) * ‖f‖) (by positivity)
    (fun N => reversible_finite_representation R A hδ0 hδ1 hcomm hspec N f)
  have hconst : 4 * ((4 / δ) * ‖f‖) = (16 / δ) * ‖f‖ := by ring
  rwa [hconst] at h

/-- **Theorem (`CT:Theorem 7`, nonreversible form-bound case):**
`J_2(P_n f : n ≥ 0) ≤ (16 * C^2) * ‖f‖_2`. -/
theorem ct_theorem_7_form {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (R : RotaInput ν)
    (A : ℕ → MarkovOp ν) {C : ℝ} (hC : 1 ≤ C)
    (hcomm : ∀ i j, (A i).op * (A j).op = (A j).op * (A i).op)
    (hform : ∀ j, SatisfiesFormBound (A j).op C)
    (f : L2Space X ν) :
    jumpSeminorm2 ν (fun n x => (opProd (fun j => (A j).op) n f : X → ℂ) x)
      ≤ ENNReal.ofReal ((16 * C ^ 2) * ‖f‖) := by
  have h := jumpSeminorm2_of_finite_representation (fun n => opProd (fun j => (A j).op) n f) f
    (M := (4 * C ^ 2) * ‖f‖) (by positivity)
    (fun N => formBound_finite_representation R A hC hcomm hform N f)
  have hconst : 4 * ((4 * C ^ 2) * ‖f‖) = (16 * C ^ 2) * ‖f‖ := by ring
  rwa [hconst] at h

universe u

/-- **Headline Introduction Theorem 5 (`thm:intromarkov`):**
Let `(X, ν)` be a probability space and `A_1, A_2, ...` commuting self-adjoint Markov operators
on `L^2(ν)` with spectra in `[-1 + δ, 1]` (`0 < δ ≤ 1`), `P_0 = I`, `P_n = A_1 ⋯ A_n`.
Then for every `f ∈ L^2(ν)`, `P_n f` converges almost everywhere and in `L^2(ν)`,
`‖sup_{n ≥ 0} |P_n f|‖_2 ≤ (1 + 12 / δ) ‖f‖_2`, and
`sup_{λ > 0} λ ‖N_λ(P_n f)^{1/2}‖_2 ≤ (16 / δ) ‖f‖_2`. -/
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
  obtain ⟨hmax, _, hae, hl2⟩ := ct_theorem_1 R M A hδ0 hδ1 hcomm hspec f
  exact ⟨hae, hl2, hmax, ct_theorem_7_reversible R A hδ0 hδ1 hcomm hspec f⟩

end

end JumpsMultipleErgodic.MarkovJumps
