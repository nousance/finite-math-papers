module

public import Mathlib.Data.Fintype.BigOperators
public import Review.DiagonalMomentProof.Pairs

@[expose] public section

/-! # The conditional law of the paired rows

ρ places the pairs of rows and the other rows. Given the other rows and the sum of every pair, a regular table is a
family of balanced sets of positions. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset DiagonalMoment
open DiagonalIdentities (Regular w)
open scoped Classical

variable {m n d e : ℕ} {X κ : Type} [Fintype X] [Fintype κ]

/-- The positions where the rows of pair a differ. -/
def dif' (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) (H : Fin m → Fin n → Bool) (a : X) : Finset (Fin n) :=
  dis (ρ (.inl (.inl a))) (ρ (.inl (.inr a))) H

/-- The ones of the first row of pair a among them. -/
def sel (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) (H : Fin m → Fin n → Bool) (a : X) : Finset (Fin n) :=
  (dif' ρ H a).filter fun l => H (ρ (.inl (.inl a))) l = true

/-- The table with the halves A. -/
def putAll (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) (H : Fin m → Fin n → Bool) (A : X → Finset (Fin n)) : Fin m → Fin n → Bool :=
  fun r l => match ρ.symm r with
    | .inl (.inl a) => if l ∈ dif' ρ H a then decide (l ∈ A a) else H r l
    | .inl (.inr a) => if l ∈ dif' ρ H a then decide (l ∉ A a) else H r l
    | .inr _ => H r l

/-- What is kept: the other rows, the intersections and the unions. -/
def keep (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) (H : Fin m → Fin n → Bool) : (κ → Fin n → Bool) × (X → Fin n → Bool) × (X → Fin n → Bool) :=
  (fun c => H (ρ (.inr c)), fun a l => H (ρ (.inl (.inl a))) l && H (ρ (.inl (.inr a))) l,
    fun a l => H (ρ (.inl (.inl a))) l || H (ρ (.inl (.inr a))) l)

variable (ρ : (X ⊕ X) ⊕ κ ≃ Fin m)

lemma put1 (H : Fin m → Fin n → Bool) (A : X → Finset (Fin n)) (a : X) (l : Fin n) :
    putAll ρ H A (ρ (.inl (.inl a))) l = if l ∈ dif' ρ H a then decide (l ∈ A a) else H (ρ (.inl (.inl a))) l := by
  unfold putAll; rw [Equiv.symm_apply_apply]

lemma put2 (H : Fin m → Fin n → Bool) (A : X → Finset (Fin n)) (a : X) (l : Fin n) :
    putAll ρ H A (ρ (.inl (.inr a))) l = if l ∈ dif' ρ H a then decide (l ∉ A a) else H (ρ (.inl (.inr a))) l := by
  unfold putAll; rw [Equiv.symm_apply_apply]

lemma put3 (H : Fin m → Fin n → Bool) (A : X → Finset (Fin n)) (c : κ) (l : Fin n) :
    putAll ρ H A (ρ (.inr c)) l = H (ρ (.inr c)) l := by
  unfold putAll; rw [Equiv.symm_apply_apply]

lemma mem_dif {H : Fin m → Fin n → Bool} {a : X} {l : Fin n} : l ∈ dif' ρ H a ↔ H (ρ (.inl (.inl a))) l ≠ H (ρ (.inl (.inr a))) l := by
  simp [dif', dis]

lemma keep_put (H : Fin m → Fin n → Bool) (A : X → Finset (Fin n)) : keep ρ (putAll ρ H A) = keep ρ H := by
  unfold keep
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext c l; exact put3 ρ H A c l
  · funext a l
    simp only [put1, put2]
    by_cases h : l ∈ dif' ρ H a
    · have h' := (mem_dif ρ).1 h
      simp only [h, if_true]
      revert h'; by_cases l ∈ A a <;> cases H (ρ (.inl (.inl a))) l <;> cases H (ρ (.inl (.inr a))) l <;> simp [*]
    · simp only [h, if_false]
  · funext a l
    simp only [put1, put2]
    by_cases h : l ∈ dif' ρ H a
    · have h' := (mem_dif ρ).1 h
      simp only [h, if_true]
      revert h'; by_cases l ∈ A a <;> cases H (ρ (.inl (.inl a))) l <;> cases H (ρ (.inl (.inr a))) l <;> simp [*]
    · simp only [h, if_false]

lemma dif_keep {H K : Fin m → Fin n → Bool} (h : keep ρ K = keep ρ H) (a : X) : dif' ρ K a = dif' ρ H a := by
  have h1 := congrArg (fun z => z.2.1 a) h
  have h2 := congrArg (fun z => z.2.2 a) h
  ext l
  have h1 := congr_fun h1 l
  have h2 := congr_fun h2 l
  simp only [keep] at h1 h2
  rw [mem_dif, mem_dif]
  revert h1 h2
  cases K (ρ (.inl (.inl a))) l <;> cases K (ρ (.inl (.inr a))) l <;> cases H (ρ (.inl (.inl a))) l <;> cases H (ρ (.inl (.inr a))) l <;> simp

lemma put_sel {H K : Fin m → Fin n → Bool} (h : keep ρ K = keep ρ H) : putAll ρ H (sel ρ K) = K := by
  funext r l
  obtain ⟨x, rfl⟩ := ρ.surjective r
  rcases x with (a | a) | c
  · rw [put1]
    by_cases c : l ∈ dif' ρ H a
    · rw [ite_eq_left c]; simp [sel, dif_keep ρ h, c]
    · rw [ite_eq_right c]
      have h1 := congr_fun (congrArg (fun z => z.2.1 a) h) l
      have h2 := congr_fun (congrArg (fun z => z.2.2 a) h) l
      have c' := c
      rw [← dif_keep ρ h] at c'
      rw [mem_dif, not_not] at c c'
      simp only [keep, c, c', Bool.and_self] at h1
      rw [c, c', h1]
  · rw [put2]
    by_cases c : l ∈ dif' ρ H a
    · rw [ite_eq_left c]
      have c' := c
      rw [← dif_keep ρ h, mem_dif] at c'
      simp only [sel, dif_keep ρ h, mem_filter, c, true_and]
      revert c'; cases K (ρ (.inl (.inl a))) l <;> cases K (ρ (.inl (.inr a))) l <;> simp
    · rw [ite_eq_right c]
      have h1 := congr_fun (congrArg (fun z => z.2.1 a) h) l
      have c' := c
      rw [← dif_keep ρ h] at c'
      rw [mem_dif, not_not] at c c'
      simp only [keep, c, c', Bool.and_self] at h1
      exact h1.symm
  · rw [put3]
    exact (congr_fun (congrArg (fun z => z.1 c) h) l).symm

lemma sel_put (H : Fin m → Fin n → Bool) {A : X → Finset (Fin n)} (hA : ∀ a, A a ⊆ dif' ρ H a) : sel ρ (putAll ρ H A) = A := by
  funext a
  ext l
  unfold sel
  rw [dif_keep ρ (keep_put ρ H A), mem_filter, put1]
  constructor
  · rintro ⟨h1, h2⟩; simpa [h1] using h2
  · intro h; exact ⟨hA a h, by simp [hA a h, h]⟩

/-- Half the size of the discordant sets. -/
lemma halves {H : Fin m → Fin n → Bool} (h : Regular d e H) (a : X) : #(dif' ρ H a) = 2 * #(sel ρ H a) := by
  have ij : ρ (.inl (.inl a)) ≠ ρ (.inl (.inr a)) := by intro h; simpa using ρ.injective h
  obtain ⟨k, hk, f⟩ := fiber ij h
  have mem : H ∈ (tables m n d e).filter fun K => key (ρ (.inl (.inl a))) (ρ (.inl (.inr a))) K = key (ρ (.inl (.inl a))) (ρ (.inl (.inr a))) H :=
    mem_filter.2 ⟨by simpa [tables] using h, rfl⟩
  rw [f] at mem
  obtain ⟨A, hA, eA⟩ := mem_image.1 mem
  obtain ⟨A1, A2⟩ := mem_powersetCard.1 hA
  have : sel ρ H a = A := by
    ext l
    unfold sel dif'
    rw [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have c : H (ρ (.inl (.inl a))) l ≠ H (ρ (.inl (.inr a))) l := by simpa [dis] using h1
      rw [← eA] at h2; simpa [put, c] using h2
    · intro h1
      have c : H (ρ (.inl (.inl a))) l ≠ H (ρ (.inl (.inr a))) l := by simpa [dis] using A1 h1
      refine ⟨A1 h1, ?_⟩
      rw [← eA]; simp [put, c, h1]
  unfold dif' at *
  rw [this, A2, hk]

/-- The class of H is parametrized by the halves. -/
lemma classes {H : Fin m → Fin n → Bool} (h : Regular d e H) :
    (tables m n d e).filter (fun K => keep ρ K = keep ρ H) =
      (Fintype.piFinset fun a => (dif' ρ H a).powersetCard #(sel ρ H a)).image (putAll ρ H) := by
  have rows : ∀ K : Fin m → Fin n → Bool, keep ρ K = keep ρ H → ∀ a,
      #{l | K (ρ (.inl (.inl a))) l = true} = #(sel ρ K a) + #{l ∈ (dif' ρ H a)ᶜ | H (ρ (.inl (.inl a))) l = true} ∧
      #{l | K (ρ (.inl (.inr a))) l = true} = (#(dif' ρ H a) - #(sel ρ K a)) + #{l ∈ (dif' ρ H a)ᶜ | H (ρ (.inl (.inl a))) l = true} := by
    intro K hK a
    have K1 := put_sel ρ hK
    have p1 : ∀ l, K (ρ (.inl (.inl a))) l = if l ∈ dif' ρ H a then decide (l ∈ sel ρ K a) else H (ρ (.inl (.inl a))) l := by
      intro l; conv_lhs => rw [← K1]
      exact put1 ρ H _ a l
    have p2 : ∀ l, K (ρ (.inl (.inr a))) l = if l ∈ dif' ρ H a then decide (l ∉ sel ρ K a) else H (ρ (.inl (.inr a))) l := by
      intro l; conv_lhs => rw [← K1]
      exact put2 ρ H _ a l
    have s : sel ρ K a ⊆ dif' ρ H a := by rw [← dif_keep ρ hK]; exact filter_subset _ _
    constructor
    · rw [count_split _ (dif' ρ H a)]
      congr 2
      · ext l; rw [mem_filter, p1]
        constructor
        · rintro ⟨h1, h2⟩; simpa [h1] using h2
        · intro h1; exact ⟨s h1, by simp [s h1, h1]⟩
      · ext l; rw [mem_filter, mem_filter, mem_compl]
        exact and_congr_right fun h1 => by rw [p1, ite_eq_right h1]
    · rw [count_split _ (dif' ρ H a), ← card_sdiff_of_subset s]
      congr 2
      · ext l; rw [mem_filter, p2, mem_sdiff]
        exact and_congr_right fun h1 => by simp [h1]
      · ext l; rw [mem_filter, mem_filter, mem_compl]
        refine and_congr_right fun h1 => ?_
        have h2 := h1
        rw [mem_dif, not_not] at h2
        rw [p2, ite_eq_right h1, h2]
  ext K
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hK : Regular d e K := by simpa [tables] using h1
    refine ⟨sel ρ K, Fintype.mem_piFinset.2 fun a => mem_powersetCard.2 ⟨by rw [← dif_keep ρ h2]; exact filter_subset _ _, ?_⟩, put_sel ρ h2⟩
    have r1 := (rows K h2 a).1
    have r2 := (rows H rfl a).1
    rw [hK.1] at r1; rw [h.1] at r2; omega
  · rintro ⟨A, hA, rfl⟩
    have kA := keep_put ρ H A
    have hA' := fun a => mem_powersetCard.1 (Fintype.mem_piFinset.1 hA a)
    have sA := sel_put ρ H fun a => (hA' a).1
    refine ⟨?_, kA⟩
    have : Regular d e (putAll ρ H A) := by
      constructor
      · intro r
        obtain ⟨x, rfl⟩ := ρ.surjective r
        rcases x with (a | a) | c
        · rw [(rows _ kA a).1, sA, (hA' a).2, ← (rows H rfl a).1, h.1]
        · rw [(rows _ kA a).2, sA, (hA' a).2, ← (rows H rfl a).2, h.1]
        · rw [← h.1 (ρ (.inr c))]; congr 1; ext l; rw [mem_filter, mem_filter, put3]
      · intro l
        have cnt : ∀ K : Fin m → Fin n → Bool, #{r | K r l = true} = ∑ a, ((if K (ρ (.inl (.inl a))) l = true then 1 else 0) +
            (if K (ρ (.inl (.inr a))) l = true then 1 else 0)) + ∑ c, (if K (ρ (.inr c)) l = true then 1 else 0) := by
          intro K
          rw [card_filter, ← Equiv.sum_comp ρ, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_add_distrib]
        rw [cnt, ← h.2 l, cnt H]
        congr 1
        · apply sum_congr rfl; intro a _
          rw [put1, put2]
          by_cases c : l ∈ dif' ρ H a
          · have c' := (mem_dif ρ).1 c
            simp only [c, if_true]
            revert c'; by_cases l ∈ A a <;> cases H (ρ (.inl (.inl a))) l <;> cases H (ρ (.inl (.inr a))) l <;> simp [*]
          · simp only [c, if_false]
        · exact sum_congr rfl fun c _ => by rw [put3]
    simpa [tables] using this

/-- A bound for every class is a bound for all tables. The property may depend on the class. -/
theorem by_class (θ : (Fin m → Fin n → Bool) → ℝ) (Q : (X → Finset (Fin n)) → (X → Finset (Fin n)) → (Fin m → Fin n → Bool) → Prop)
    (hQ : ∀ H K, keep ρ K = keep ρ H → ∀ A, Q (dif' ρ K) A K ↔ Q (dif' ρ H) A H) {ε : ℝ}
    (h : ∀ H, Regular d e H → (#((Fintype.piFinset fun a => (dif' ρ H a).powersetCard #(sel ρ H a)).filter fun A => Q (dif' ρ H) A H) : ℝ) ≤
      ε * #(Fintype.piFinset fun a => (dif' ρ H a).powersetCard #(sel ρ H a))) :
    (#((tables m n d e).filter fun H => Q (dif' ρ H) (sel ρ H) H) : ℝ) ≤ ε * #(tables m n d e) := by
  have m1 : ∀ s : Finset (Fin m → Fin n → Bool), s ⊆ tables m n d e →
      (#s : ℝ) = ∑ z ∈ (tables m n d e).image (keep ρ), (#(s.filter fun K => keep ρ K = z) : ℝ) := by
    intro s hs
    exact_mod_cast card_eq_sum_card_fiberwise (f := keep ρ) (fun K hK => mem_coe.2 (mem_image_of_mem _ (hs (mem_coe.1 hK))))
  rw [m1 _ (filter_subset _ _), m1 _ subset_rfl, mul_sum]
  apply sum_le_sum; intro z hz
  obtain ⟨H, hH, rfl⟩ := mem_image.1 hz
  have hr : Regular d e H := by simpa [tables] using hH
  have inj : Set.InjOn (putAll ρ H) (Fintype.piFinset fun a => (dif' ρ H a).powersetCard #(sel ρ H a) : Set (X → Finset (Fin n))) := by
    intro A hA B hB eq
    rw [← sel_put ρ H fun a => (mem_powersetCard.1 (Fintype.mem_piFinset.1 (mem_coe.1 hA) a)).1, eq,
      sel_put ρ H fun a => (mem_powersetCard.1 (Fintype.mem_piFinset.1 (mem_coe.1 hB) a)).1]
  have e1 : ((tables m n d e).filter fun K => Q (dif' ρ K) (sel ρ K) K).filter (fun K => keep ρ K = keep ρ H) =
      ((Fintype.piFinset fun a => (dif' ρ H a).powersetCard #(sel ρ H a)).filter fun A => Q (dif' ρ H) A H).image (putAll ρ H) := by
    rw [filter_comm, classes ρ hr]
    ext K
    rw [mem_filter, mem_image, mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, q⟩
      rw [hQ _ _ (keep_put ρ H A), sel_put ρ H fun a => (mem_powersetCard.1 (Fintype.mem_piFinset.1 hA a)).1] at q
      exact ⟨A, mem_filter.2 ⟨hA, q⟩, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨hA, q⟩ := mem_filter.1 hA
      refine ⟨⟨A, hA, rfl⟩, ?_⟩
      rw [hQ _ _ (keep_put ρ H A), sel_put ρ H fun a => (mem_powersetCard.1 (Fintype.mem_piFinset.1 hA a)).1]
      exact q
  rw [e1, classes ρ hr, card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ _))), card_image_of_injOn inj]
  exact h H hr

end DiagonalFourth
