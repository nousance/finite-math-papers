module

public import Review.ExpansionSecondProof.Prescriptions

@[expose] public section

/-! # The probability of a pair or a four -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n : ℕ}

/-! ## Indices -/

/-- The elements of S after its first one. -/
def tail (S : Finset (Fin m)) : Finset (Fin m) := S.filter fun i => ∃ j ∈ S, j < i

theorem card_tail {S : Finset (Fin m)} (hS : S.Nonempty) : (tail S).card = S.card - 1 := by
  have : tail S = S.erase (S.min' hS) := by
    ext i
    rw [tail, mem_filter, mem_erase]
    constructor
    · rintro ⟨hi, j, hj, hji⟩
      exact ⟨fun h => absurd (S.min'_le j hj) (not_le.mpr (h ▸ hji)), hi⟩
    · rintro ⟨hne, hi⟩
      exact ⟨hi, S.min' hS, S.min'_mem hS, lt_of_le_of_ne (S.min'_le i hi) (Ne.symm hne)⟩
  rw [this, card_erase_of_mem (S.min'_mem hS)]

abbrev Lab (m : ℕ) := (_ : Finset (Fin m)) × Finset (Fin m)

/-- The signed k-sets up to a global sign. -/
def Q (m k : ℕ) : Finset (Lab m) := (powersetCard k univ).sigma fun S => (tail S).powerset

theorem mem_Q {k : ℕ} {q : Lab m} : q ∈ Q m k ↔ q.1.card = k ∧ q.2 ⊆ tail q.1 := by
  rw [Q, mem_sigma, mem_powersetCard, mem_powerset]
  simp

theorem Q_sub {k : ℕ} {q : Lab m} (h : q ∈ Q m k) : q.2 ⊆ q.1 :=
  (mem_Q.mp h).2.trans (filter_subset _ _)

theorem sum_Q {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ q ∈ Q m k, f q.2.card = m.choose k * ∑ j ∈ range k, ((k-1).choose j : ℝ) * f j := by
  rw [Q, sum_sigma]
  have h (S) (hS : S ∈ powersetCard k (univ : Finset (Fin m))) :
      ∑ T ∈ (tail S).powerset, f T.card = ∑ j ∈ range k, ((k-1).choose j : ℝ) * f j := by
    have hS := (mem_powersetCard.mp hS).2
    have hne : S.Nonempty := card_pos.mp (by omega)
    rw [sum_powerset_apply_card, card_tail hne, hS, Nat.sub_add_cancel hk]
    exact sum_congr rfl fun j _ => nsmul_eq_mul _ _
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The vector of a signed set. -/
def lv (q : Lab m) : Fin m → ℤ := sv q.1 q.2

theorem lv_ne {q : Lab m} {j : Fin m} : lv q j ≠ 0 ↔ j ∈ q.1 := by
  unfold lv sv
  by_cases h : j ∈ q.1
  · by_cases h' : j ∈ q.2 <;> simp [h, h']
  · simp [h]

theorem first_mem {k : ℕ} (hk : 1 ≤ k) {q : Lab m} (h : q ∈ Q m k) :
    ∃ j ∈ q.1, lv q j = 1 ∧ ∀ i ∈ q.1, j ≤ i := by
  obtain ⟨h₁, h₂⟩ := mem_Q.mp h
  have hne : q.1.Nonempty := card_pos.mp (by omega)
  refine ⟨q.1.min' hne, min'_mem _ _, ?_, fun i hi => min'_le _ _ hi⟩
  unfold lv sv
  rw [ite_eq_left (min'_mem _ _), ite_eq_right]
  intro h
  obtain ⟨j, hj, hlt⟩ := (mem_filter.mp (h₂ h)).2
  exact absurd (min'_le _ _ hj) (not_le.mpr hlt)

/-- Vectors of one magnitude are multiples of signed sets. -/
theorem exists_lab {k : ℕ} (hk : 1 ≤ k) {z : Fin m → ℤ} (hz : sz z = k) {c : ℤ} (hc₀ : 0 < c)
    (hc : ∀ j, z j ≠ 0 → |z j| = c) : ∃ q ∈ Q m k, ∃ a : ℤ, a ≠ 0 ∧ ∀ j, z j = a * lv q j := by
  set S := univ.filter fun j => z j ≠ 0 with hS
  have hne : S.Nonempty := card_pos.mp (by change 0 < sz z; omega)
  let i₀ := S.min' hne
  have hi₀ : z i₀ ≠ 0 := (mem_filter.mp (S.min'_mem hne)).2
  refine ⟨⟨S, S.filter fun j => z j = -z i₀⟩, mem_Q.mpr ⟨hz, ?_⟩, z i₀, hi₀, fun j => ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨h₁, i₀, S.min'_mem hne, lt_of_le_of_ne (S.min'_le j h₁) ?_⟩
    intro h
    rw [← h] at h₂
    exact hi₀ (by omega)
  · unfold lv sv
    dsimp only
    by_cases hj : z j = 0
    · rw [ite_eq_right (fun h : j ∈ S => (mem_filter.mp h).2 hj), hj, mul_zero]
    · have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj⟩
      rw [ite_eq_left hjS]
      have h₁ : |z j| = |z i₀| := (hc j hj).trans (hc i₀ hi₀).symm
      rcases abs_eq_abs.mp h₁ with h | h
      · rw [ite_eq_right, h, mul_one]
        intro h'
        have := (mem_filter.mp h').2
        omega
      · rw [ite_eq_left (mem_filter.mpr ⟨hjS, h⟩), h]; ring

theorem lv_eq {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') {q q' : Lab m} (hq : q ∈ Q m k)
    (hq' : q' ∈ Q m k') {j : Fin m} (hj : lv q j ≠ 0)
    (h : ∀ i, lv q j * lv q' i = lv q' j * lv q i) : q = q' := by
  -- equal supports
  have hs (i) : i ∈ q'.1 → i ∈ q.1 := by
    intro hi
    rw [← lv_ne] at hi ⊢
    intro h0
    have := h i
    rw [h0, mul_zero] at this
    exact hi ((mul_eq_zero.mp this).resolve_left hj)
  obtain ⟨a, ha, ha', hamin⟩ := first_mem hk hq
  obtain ⟨b, hb, hb', hbmin⟩ := first_mem hk' hq'
  have hj' : lv q' j ≠ 0 := by
    intro h0
    have := h b
    rw [h0, zero_mul, hb', mul_one] at this
    exact hj this
  have hs' (i) : i ∈ q.1 → i ∈ q'.1 := by
    intro hi
    rw [← lv_ne] at hi ⊢
    intro h0
    have := h i
    rw [h0, mul_zero] at this
    exact hi ((mul_eq_zero.mp this.symm).resolve_left hj')
  have hab : a = b := le_antisymm (hamin b (hs b hb)) (hbmin a (hs' a ha))
  have h₁ : lv q j = lv q' j := by
    have := h a
    rw [ha', mul_one] at this
    rw [hab, hb', mul_one] at this
    exact this
  have h₂ (i) : lv q' i = lv q i := by
    have := h i
    rw [← h₁] at this
    exact mul_left_cancel₀ hj this
  have e₁ : q.1 = q'.1 := by ext i; exact ⟨hs' i, hs i⟩
  have e₂ : q.2 = q'.2 := by
    ext i
    have g (q : Lab m) (k : ℕ) (hq : q ∈ Q m k) : i ∈ q.2 ↔ lv q i = -1 := by
      unfold lv sv
      by_cases h : i ∈ q.1
      · by_cases h' : i ∈ q.2 <;> simp [h, h']
      · have : i ∉ q.2 := fun h' => h (Q_sub hq h')
        simp [h, this]
    rw [g q k hq, g q' k' hq', h₂]
  exact Sigma.ext e₁ (heq_of_eq e₂)

/-! ## Two prescriptions -/

/-- Two prescriptions on one row have two pivots. -/
theorem mass_two_pivots {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c)
    {z z' : Fin m → ℤ} {j k : Fin m} (hj : z j ≠ 0) (h : z j * z' k ≠ z' j * z k) :
    mass (weight fun _ : Fin m => l) (fun y => dot3 z y = 0 ∧ dot3 z' y = 0) ≤ c^2 := by
  let u (i : Fin m) : ℤ := z j * z' i - z' j * z i
  have hu : u ≠ 0 := fun h0 => h (sub_eq_zero.mp (congrFun h0 k))
  have huj : u j = 0 := by change z j * z' j - z' j * z j = 0; ring
  have hlaw := Law.weight (ι := Fin m) fun _ => hl
  have h₁ := mass_fresh (fun _ : Fin m => hl) j (fun y => dot3 u y = 0)
    (fun y a => dot3 z (update y j a) = 0)
    (fun y a => by rw [dot3_update, huj, zero_mul, add_zero])
    (fun y a => by funext b; rw [update_idem]) (c := c)
    fun y _ => mass_single hc hc₀ _ fun a b ha hb => by
      rw [dot3_update] at ha hb
      have : z j * (letter3 a - letter3 b) = 0 := by linear_combination ha - hb
      exact letter3_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hj))
  simp only [update_eq_self] at h₁
  refine (mass_mono hlaw.nonneg fun y hy => ?_).trans (h₁.trans ?_)
  · refine ⟨?_, hy.1⟩
    rw [dot3_combine, hy.1, hy.2]; ring
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mass_dot3_le hl hc hc₀ u hu 0) hc₀

theorem mass_same {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c)
    {z z' : Fin m → ℤ} {j k : Fin m} (hj : z j ≠ 0) (h : z j * z' k ≠ z' j * z k) :
    mass (weight fun _ : Fin n => weight fun _ : Fin m => l) (fun M => Rel M z ∧ Rel M z') ≤
      (c^2)^n := by
  have h₁ := mass_forall (fun _ : Fin n => weight fun _ : Fin m => l)
    (fun _ y => dot3 z y = 0 ∧ dot3 z' y = 0)
  refine (le_of_eq ((mass_congr fun M => ?_).trans h₁)).trans ?_
  · exact forall_and.symm
  · refine (prod_le_prod₀ (fun _ _ => mass_nonneg (Law.weight fun _ => hl).nonneg _)
      fun _ _ => mass_two_pivots hl hc hc₀ hj h).trans_eq ?_
    simp

/-- A prescription for the columns and one for the rows. -/
theorem mass_cross {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : Fin m → ℤ} {x : Fin n → ℤ} (hz : z ≠ 0) (hx : x ≠ 0) {a : ℕ}
    (hza : sz z ≤ a) (hxa : sz x ≤ a) :
    mass (weight fun _ : Fin n => weight fun _ : Fin m => l) (fun M => Rel M z ∧ Rel (flip3 M) x) ≤
      c^((n-a)+(m-a)) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hj₀ : z j₀ ≠ 0 := hj₀
  have hi₀ : x i₀ ≠ 0 := hi₀
  rw [mass_uncurry]
  let J₁ : Finset (Fin n × Fin m) := (univ.filter fun i => x i = 0) ×ˢ {j₀}
  let J₂ : Finset (Fin n × Fin m) := {i₀} ×ˢ (univ.filter fun j => z j = 0)
  have m₁ (i j) : (i, j) ∈ J₁ ↔ x i = 0 ∧ j = j₀ := by
    simp only [J₁, mem_product, mem_filter, mem_univ, true_and, mem_singleton]
  have m₂ (i j) : (i, j) ∈ J₂ ↔ i = i₀ ∧ z j = 0 := by
    simp only [J₂, mem_product, mem_filter, mem_univ, true_and, mem_singleton]
  let T (A : Fin n × Fin m → Fin 3) (p : Fin n × Fin m) (b : Fin 3) : Prop :=
    if p.2 = j₀ then dot3 z (update (fun j => A (p.1, j)) j₀ b) = 0
      else dot3 x (update (fun i => A (i, p.2)) i₀ b) = 0
  have hlaw := Law.weight (ι := Fin n × Fin m) fun _ => hl
  have h := expose_event (ι := Fin n × Fin m) (R := Fin 3) (w := fun _ => l) (fun _ => hl) (J₁ ∪ J₂)
    (fun _ => True) (fun A p b => p ∈ J₁ ∪ J₂ → T A p b) (fun _ _ _ => Iff.rfl)
    (fun A B hAB => by
      funext p b
      obtain ⟨i, j⟩ := p
      refine propext (forall_congr' fun hp => ?_)
      dsimp only [T]
      by_cases hj : j = j₀
      · rw [ite_eq_left hj, ite_eq_left hj]
        have hi : x i = 0 := by
          rcases mem_union.mp hp with h | h
          · exact ((m₁ i j).mp h).1
          · exact absurd ((m₂ i j).mp h).2 (hj ▸ hj₀)
        have : update (fun j => A (i, j)) j₀ b = update (fun j => B (i, j)) j₀ b := by
          funext k
          by_cases hk : k = j₀
          · rw [hk, update_self, update_self]
          · rw [update_of_ne hk, update_of_ne hk]
            refine hAB _ fun h => ?_
            rcases mem_union.mp h with h | h
            · exact hk ((m₁ i k).mp h).2
            · exact hi₀ (((m₂ i k).mp h).1 ▸ hi)
        rw [this]
      · rw [ite_eq_right hj, ite_eq_right hj]
        have hi : z j = 0 := by
          rcases mem_union.mp hp with h | h
          · exact absurd ((m₁ i j).mp h).2 hj
          · exact ((m₂ i j).mp h).2
        have : update (fun i => A (i, j)) i₀ b = update (fun i => B (i, j)) i₀ b := by
          funext k
          by_cases hk : k = i₀
          · rw [hk, update_self, update_self]
          · rw [update_of_ne hk, update_of_ne hk]
            refine hAB _ fun h => ?_
            rcases mem_union.mp h with h | h
            · exact hj ((m₁ k j).mp h).2
            · exact hk ((m₂ k j).mp h).1
        rw [this]) hc₀
    (fun A _ p hp => by
      refine mass_single hc hc₀ _ fun a b ha hb => ?_
      have ha := ha hp
      have hb := hb hp
      dsimp only [T] at ha hb
      by_cases hj : p.2 = j₀
      · rw [ite_eq_left hj, dot3_update] at ha hb
        have : z j₀ * (letter3 a - letter3 b) = 0 := by linear_combination ha - hb
        exact letter3_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hj₀))
      · rw [ite_eq_right hj, dot3_update] at ha hb
        have : x i₀ * (letter3 a - letter3 b) = 0 := by linear_combination ha - hb
        exact letter3_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hi₀)))
  refine (mass_mono hlaw.nonneg fun A hA => ?_).trans (h.trans ?_)
  · refine ⟨trivial, fun p hp _ => ?_⟩
    obtain ⟨i, j⟩ := p
    dsimp only [T]
    by_cases hj : j = j₀
    · subst hj
      rw [ite_eq_left rfl]
      have e : update (fun k => A (i, k)) j (A (i, j)) = fun k => A (i, k) :=
        update_eq_self j fun k => A (i, k)
      rw [e]; exact hA.1 i
    · rw [ite_eq_right hj]
      have hi : i = i₀ := by
        rcases mem_union.mp hp with h | h
        · exact absurd ((m₁ i j).mp h).2 hj
        · exact ((m₂ i j).mp h).1
      subst hi
      have e : update (fun k => A (k, j)) i (A (i, j)) = fun k => A (k, j) :=
        update_eq_self i fun k => A (k, j)
      rw [e]; exact hA.2 j
  · have hle : mass (weight fun _ : Fin n × Fin m => l) (fun _ => True) ≤ 1 := mass_le_one hlaw _
    refine (mul_le_of_le_one_right (by positivity) hle).trans
      (pow_le_pow_of_le_one hc₀ hc₁ ?_)
    have hdis : Disjoint J₁ J₂ := by
      rw [disjoint_left]
      rintro ⟨i, j⟩ h₁ h₂
      exact hi₀ (((m₂ i j).mp h₂).1 ▸ ((m₁ i j).mp h₁).1)
    rw [card_union_of_disjoint hdis, card_product, card_product, card_singleton, card_singleton,
      mul_one, one_mul]
    have c₁ : (univ.filter fun i => x i = 0).card + sz x = n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = 0)
      rw [card_univ, Fintype.card_fin] at this; exact this
    have c₂ : (univ.filter fun i => z i = 0).card + sz z = m := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => z i = 0)
      rw [card_univ, Fintype.card_fin] at this; exact this
    omega

/-! ## The union -/

/-- The array or its transpose. -/
def side (b : Bool) (M : Fin n → Fin n → Fin 3) : Fin n → Fin n → Fin 3 := if b then flip3 M else M

theorem mass_side (b : Bool) (l : Fin 3 → ℝ) (E : (Fin n → Fin n → Fin 3) → Prop) :
    mass (weight fun _ : Fin n => weight fun _ : Fin n => l) (fun M => E (side b M)) =
      mass (weight fun _ : Fin n => weight fun _ : Fin n => l) E := by
  cases b
  · rfl
  · exact mass_flip3 l E

theorem mass_rel_lv {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {k : ℕ} {q : Lab n} (hq : q ∈ Q n k) :
    mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) (fun M => Rel M (lv q)) =
      vk ρ δ k q.2.card ^ n := by
  have h := mass_forall (fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
    (fun _ y => dot3 (lv q) y = 0)
  refine Eq.trans h ?_
  unfold lv
  rw [prod_const, card_univ, Fintype.card_fin, mass_sv hl (Q_sub hq), (mem_Q.mp hq).1]

theorem lv_ne_zero {k : ℕ} (hk : 1 ≤ k) {q : Lab n} (hq : q ∈ Q n k) : lv q ≠ 0 := by
  obtain ⟨j, hj, _⟩ := first_mem hk hq
  intro h0
  exact lv_ne.mpr hj (by rw [h0]; rfl)

theorem sz_lv {k : ℕ} {q : Lab n} (hq : q ∈ Q n k) : sz (lv q) = k := by
  unfold sz
  simp only [lv_ne]
  rw [filter_mem_eq_inter, univ_inter]
  exact (mem_Q.mp hq).1

theorem mass_pair {ρ δ c : ℝ} (hl : Law (entry3 ρ δ)) (hc : ∀ a, entry3 ρ δ a ≤ c) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {i i' : Bool × Lab n} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') (h4 : k ≤ 4)
    (h4' : k' ≤ 4) (hi : i.2 ∈ Q n k) (hi' : i'.2 ∈ Q n k') (hne : i ≠ i') :
    mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
      (fun M => Rel (side i.1 M) (lv i.2) ∧ Rel (side i'.1 M) (lv i'.2)) ≤ c^((n-4)+(n-4)) := by
  obtain ⟨b, q⟩ := i
  obtain ⟨b', q'⟩ := i'
  dsimp only at hi hi' ⊢
  have hlaw := Law.weight (ι := Fin n) fun _ => Law.weight (ι := Fin n) fun _ => hl
  by_cases hb : b = b'
  · subst hb
    rw [mass_side b (entry3 ρ δ) fun M => Rel M (lv q) ∧ Rel M (lv q')]
    have hq : q ≠ q' := fun h => hne (by rw [h])
    obtain ⟨j, hj, _⟩ := first_mem hk hi
    have hj := lv_ne.mpr hj
    have : ∃ a, lv q j * lv q' a ≠ lv q' j * lv q a := by
      by_contra! h
      exact hq (lv_eq hk hk' hi hi' hj h)
    obtain ⟨a, ha⟩ := this
    refine (mass_same hl hc hc₀ hj ha).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hc₀ hc₁ (by omega)
  · have h₁ := mass_cross (m := n) (n := n) hl hc hc₀ hc₁ (lv_ne_zero hk hi) (lv_ne_zero hk' hi')
      (a := 4) (by rw [sz_lv hi]; exact h4) (by rw [sz_lv hi']; exact h4')
    have h₂ := mass_cross (m := n) (n := n) hl hc hc₀ hc₁ (lv_ne_zero hk' hi') (lv_ne_zero hk hi)
      (a := 4) (by rw [sz_lv hi']; exact h4') (by rw [sz_lv hi]; exact h4)
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact h₁
    · exact (mass_mono hlaw.nonneg fun M hM => ⟨hM.2, hM.1⟩).trans h₂
    · exact absurd rfl hb

/-- The two sums. -/
def pairs (ρ δ : ℝ) (n : ℕ) : ℝ := 2 * n.choose 2 * (vk ρ δ 2 0 ^ n + vk ρ δ 2 1 ^ n)
def fours (ρ δ : ℝ) (n : ℕ) : ℝ :=
  2 * n.choose 4 * (vk ρ δ 4 0 ^ n + 4 * vk ρ δ 4 1 ^ n + 3 * vk ρ δ 4 2 ^ n)

theorem sum_side (n : ℕ) (K : Finset (Lab n)) (f : Lab n → ℝ) :
    ∑ i ∈ (univ : Finset Bool) ×ˢ K, f i.2 = 2 * ∑ q ∈ K, f q := by
  rw [sum_product]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  norm_num

theorem Q_disjoint (n : ℕ) : Disjoint (Q n 2) (Q n 4) := by
  rw [disjoint_left]
  intro q h₁ h₂
  have := (mem_Q.mp h₁).1.symm.trans (mem_Q.mp h₂).1
  omega

theorem sum_pairs {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) (n : ℕ) :
    ∑ q ∈ Q n 2, mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
      (fun M => Rel M (lv q)) = n.choose 2 * (vk ρ δ 2 0 ^ n + vk ρ δ 2 1 ^ n) := by
  rw [sum_congr rfl fun q hq => mass_rel_lv hl hq, sum_Q (by norm_num) fun j => vk ρ δ 2 j ^ n]
  simp [sum_range_succ]

theorem sum_fours {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) (n : ℕ) :
    ∑ q ∈ Q n 4, mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
      (fun M => Rel M (lv q)) =
        n.choose 4 * (vk ρ δ 4 0 ^ n + 4 * vk ρ δ 4 1 ^ n + 3 * vk ρ δ 4 2 ^ n) := by
  rw [sum_congr rfl fun q hq => mass_rel_lv hl hq, sum_Q (by norm_num) fun j => vk ρ δ 4 j ^ n]
  have h : vk ρ δ 4 3 = vk ρ δ 4 1 := vk_symm ρ δ (k := 4) (j := 1) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, h]
  norm_num [Nat.choose]
  left; ring

theorem card_Q_le (n : ℕ) : ((Q n 2 ∪ Q n 4).card : ℝ) ≤ 10 * ((n:ℝ)+1)^4 := by
  have h₂ := sum_Q (m := n) (k := 2) (by norm_num) fun _ => 1
  have h₄ := sum_Q (m := n) (k := 4) (by norm_num) fun _ => 1
  rw [sum_const, nsmul_eq_mul, mul_one] at h₂ h₄
  norm_num [sum_range_succ, Nat.choose] at h₂ h₄
  rw [card_union_of_disjoint (Q_disjoint n)]
  push_cast
  rw [h₂, h₄]
  have c₂ : (n.choose 2 : ℝ) ≤ ((n:ℝ)+1)^4 := by
    have : (n.choose 2 : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
    calc _ ≤ (n:ℝ)^2 := this
      _ ≤ ((n:ℝ)+1)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by norm_num)
  have c₄ : (n.choose 4 : ℝ) ≤ ((n:ℝ)+1)^4 := by
    have : (n.choose 4 : ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
    exact this.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
  linarith

/-- An array with one of the prescriptions in K on either side. -/
def Hits (K : Finset (Lab n)) (M : Fin n → Fin n → Fin 3) : Prop :=
  ∃ q ∈ K, Rel M (lv q) ∨ Rel (flip3 M) (lv q)

theorem hits_bound {ρ δ c : ℝ} (hl : Law (entry3 ρ δ)) (hc : ∀ a, entry3 ρ δ a ≤ c) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {K : Finset (Lab n)} (hK : K ⊆ Q n 2 ∪ Q n 4) :
    |mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) (Hits K) -
      2 * ∑ q ∈ K, mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
        (fun M => Rel M (lv q))| ≤ 400 * ((n:ℝ)+1)^8 * (c^2)^(n-4) := by
  have hlaw := Law.weight (ι := Fin n) fun _ => Law.weight (ι := Fin n) fun _ => hl
  have hkind (q) (hq : q ∈ K) : ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ q ∈ Q n k := by
    rcases mem_union.mp (hK hq) with h | h
    · exact ⟨2, by norm_num, by norm_num, h⟩
    · exact ⟨4, by norm_num, by norm_num, h⟩
  have h := bonferroni hlaw.nonneg ((univ : Finset Bool) ×ˢ K)
    (fun i M => Rel (side i.1 M) (lv i.2)) (b := c^((n-4)+(n-4))) (by positivity)
    fun i hi i' hi' hne => by
      obtain ⟨k, h₁, h₂, h₃⟩ := hkind i.2 (mem_product.mp hi).2
      obtain ⟨k', h₁', h₂', h₃'⟩ := hkind i'.2 (mem_product.mp hi').2
      exact mass_pair hl hc hc₀ hc₁ h₁ h₁' h₂ h₂' h₃ h₃' hne
  have e₁ : ∑ i ∈ (univ : Finset Bool) ×ˢ K,
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
        (fun M => Rel (side i.1 M) (lv i.2)) = 2 * ∑ q ∈ K,
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) (fun M => Rel M (lv q)) := by
    rw [← sum_side]
    exact sum_congr rfl fun i _ => mass_side i.1 (entry3 ρ δ) fun M => Rel M (lv i.2)
  have e₂ : mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
      (fun M => ∃ i ∈ (univ : Finset Bool) ×ˢ K, Rel (side i.1 M) (lv i.2)) =
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) (Hits K) := by
    refine mass_congr fun M => ?_
    constructor
    · rintro ⟨⟨b, q⟩, hi, h⟩
      refine ⟨q, (mem_product.mp hi).2, ?_⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
    · rintro ⟨q, hq, h | h⟩
      · exact ⟨(false, q), mem_product.mpr ⟨mem_univ _, hq⟩, h⟩
      · exact ⟨(true, q), mem_product.mpr ⟨mem_univ _, hq⟩, h⟩
  rw [e₁, e₂] at h
  refine h.trans ?_
  have hcard : (((univ : Finset Bool) ×ˢ K).card : ℝ) ≤ 20 * ((n:ℝ)+1)^4 := by
    rw [card_product, card_univ, Fintype.card_bool]
    push_cast
    have : (K.card : ℝ) ≤ (Q n 2 ∪ Q n 4).card := by exact_mod_cast card_le_card hK
    linarith [card_Q_le n]
  have h₂ : c^((n-4)+(n-4)) = (c^2)^(n-4) := by rw [← pow_mul]; congr 1; ring
  rw [h₂]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc _ ≤ (20 * ((n:ℝ)+1)^4)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    _ = _ := by ring

/-- The probabilities of the pairs, and of the pairs and fours. -/
theorem hits_window : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    |mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) (Hits (Q n 2)) -
      pairs ρ δ n| ≤ 0.3^n ∧
    |mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) (Hits (Q n 2 ∪ Q n 4)) -
      (pairs ρ δ n + fours ρ δ n)| ≤ 0.3^n := by
  refine ⟨1/1000, by norm_num, ?_⟩
  filter_upwards [eventually_absorb 400 8 4 (a := 0.501^2) (b := 0.3) (by norm_num) (by norm_num)]
    with n hn ρ δ hρ hρ' hδ
  have hW : Win (1/1000) ρ δ := ⟨hρ, hρ', hδ⟩
  have hl := hW.law (by norm_num)
  have hc (a) : entry3 ρ δ a ≤ 0.501 := (hW.letter_le (by norm_num) a).trans (by norm_num)
  have h₁ := (hits_bound hl hc (by norm_num) (by norm_num)
    (K := Q n 2) subset_union_left).trans hn
  have h₂ := (hits_bound hl hc (by norm_num) (by norm_num)
    (K := Q n 2 ∪ Q n 4) Subset.rfl).trans hn
  rw [sum_pairs hl] at h₁
  rw [sum_union (Q_disjoint n), sum_pairs hl, sum_fours hl] at h₂
  constructor
  · convert h₁ using 3
    unfold pairs; ring
  · convert h₂ using 3
    unfold pairs fours; ring

end FiniteMath.SecondTerm
end
