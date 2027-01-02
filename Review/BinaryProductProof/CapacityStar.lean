module

public import Review.BinaryProductProof.CapacityForms

@[expose] public section

/-! # Stars -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical

variable {r : ℕ} {P F E : Finset (Space r)}

def Star (F : Finset (Space r)) (i j : Fin r) (s : Space r) (K : Finset (Fin r)) : Prop :=
  i ≠ j ∧ i ∉ K ∧ j ∉ K ∧ (∀ k, IsSign (s k)) ∧ ∀ f, f ∈ F ↔ Normal f ∧ ∃ k ∈ K,
    f = Pi.single i (s i) + Pi.single j (s j) + Pi.single k (s k) ∨
    f = -(Pi.single i (s i) + Pi.single j (s j) + Pi.single k (s k))

/-- Two normal forms that agree up to sign are equal. -/
theorem Normal.eq_of_neg {f g : Space r} (hf : Normal f) (hg : Normal g) (h : f = g ∨ f = -g) : f = g := by
  rcases h with h | h
  · exact h
  · exact (hg.not_neg (h ▸ hf)).elim

theorem Star.mono {i j : Fin r} {s : Space r} {K : Finset (Fin r)} (h : Star E i j s K) (sub : F ⊆ E) :
    ∃ K' ⊆ K, Star F i j s K' := by
  obtain ⟨ij, iK, jK, hs, h⟩ := h
  let g : Fin r → Space r := fun k => Pi.single i (s i) + Pi.single j (s j) + Pi.single k (s k)
  refine ⟨K.filter fun k => ∃ f ∈ F, f = g k ∨ f = -g k, filter_subset _ _, ij, ?_, ?_, hs, fun f => ?_⟩
  · exact fun h => iK (mem_filter.mp h).1
  · exact fun h => jK (mem_filter.mp h).1
  · constructor
    · intro hf
      obtain ⟨n, k, hk, e⟩ := (h f).mp (sub hf)
      exact ⟨n, k, mem_filter.mpr ⟨hk, f, hf, e⟩, e⟩
    · rintro ⟨n, k, hk, e⟩
      obtain ⟨-, f', hf', e'⟩ := mem_filter.mp hk
      have : f = f' := n.eq_of_neg ((h f').mp (sub hf')).1 (by
        change f = g k ∨ f = -g k at e
        rcases e with e | e <;> rcases e' with e' | e' <;> rw [e, e'] <;> simp)
      rwa [this]

/-- Partners that are axes point in the direction of `y`. -/
theorem star_of_many (hr : 1 ≤ r) (sub : P ⊆ half r) (sp : Spans P) (many : 5 ≤ #(extra P))
    (large : 15*2^(r-1) ≤ 32*#P) : ∃ i j s K, Star (extra P) i j s K := by
  obtain ⟨s, y, p, hy, hp, hq, ne, dir, count⟩ := common_form (hr := hr) sub sp many large
  have ysign : ∀ k, IsSign (y k) := fun k => by
    have := allPoints_sign ((mem_allForms hr sub sp).mp (axis_form hr sub sp k)) hy
    rwa [single_one_dotProduct] at this
  set T := (allForms P).filter fun u => s - u ∈ allForms P with hT
  let ax : Fin r → Space r := fun k => Pi.single k (y k)
  let K' := univ.filter fun k => ax k ∈ T
  let Out := T.filter fun u => u ∈ extra P ∨ -u ∈ extra P
  have ax_inj : Function.Injective ax := fun k l e => by
    by_contra ne
    have := congrFun e k
    simp only [ax] at this
    rw [Pi.single_eq_same, Pi.single_eq_of_ne ne] at this
    exact sign_ne_zero (ysign k) this
  have one : ∀ u ∈ T, u ⬝ᵥ y = 1 := fun u hu => dir u (mem_filter.mp hu).1 (mem_filter.mp hu).2
  have flip : ∀ u ∈ T, s - u ∈ T := fun u hu =>
    mem_filter.mpr ⟨(mem_filter.mp hu).2, by rw [sub_sub_cancel]; exact (mem_filter.mp hu).1⟩
  have cases : ∀ u ∈ T, (∃ k ∈ K', u = ax k) ∨ u ∈ Out := by
    intro u hu
    have axis : ∀ σ : ℝ, ∀ k, IsSign σ → u = Pi.single k σ → ∃ k ∈ K', u = ax k := by
      intro σ k hσ e
      have h := one u hu
      rw [e, single_dotProduct] at h
      have : σ = y k := by
        rcases hσ with rfl | rfl <;> rcases ysign k with a | a <;> rw [a] at h ⊢ <;> norm_num at h
      rw [this] at e
      exact ⟨k, mem_filter.mpr ⟨mem_univ k, by have e : u = ax k := e; rwa [← e]⟩, e⟩
    rcases mem_union.mp (mem_filter.mp hu).1 with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨k, e⟩ := mem_axes.mp h
        exact Or.inl (axis 1 k (Or.inl rfl) e.symm)
      · exact Or.inr (mem_filter.mpr ⟨hu, Or.inl h⟩)
    · obtain ⟨v, hv, e⟩ := mem_image.mp h
      rcases mem_union.mp hv with h | h
      · obtain ⟨k, e'⟩ := mem_axes.mp h
        exact Or.inl (axis (-1) k (Or.inr rfl) (by rw [← e, ← e', Pi.single_neg]))
      · exact Or.inr (mem_filter.mpr ⟨hu, Or.inr (by rw [← e, neg_neg]; exact h)⟩)
  have out_card : #Out ≤ #(extra P) := by
    refine card_le_card_of_injOn (fun u => if u ∈ extra P then u else -u) (fun u hu => ?_)
      fun u hu v hv e => ?_
    · obtain ⟨-, h⟩ := mem_filter.mp (mem_coe.mp hu)
      simp only
      split
      · exact mem_coe.mpr ‹_›
      · exact mem_coe.mpr (h.resolve_left ‹_›)
    · have a := one u (mem_filter.mp (mem_coe.mp hu)).1
      have b := one v (mem_filter.mp (mem_coe.mp hv)).1
      have : u = v ∨ u = -v := by
        simp only at e
        split at e <;> split at e
        · exact Or.inl e
        · exact Or.inr e
        · exact Or.inr (by rw [← e, neg_neg])
        · exact Or.inl (neg_injective e)
      rcases this with h | h
      · exact h
      · rw [h, neg_dotProduct, b] at a; norm_num at a
  have total : #T ≤ #K' + #Out := by
    refine (card_le_card (t := K'.image ax ∪ Out) fun u hu => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
    rcases cases u hu with ⟨k, hk, e⟩ | h
    · exact mem_union_left _ (mem_image.mpr ⟨k, hk, e.symm⟩)
    · exact mem_union_right _ h
  have inT : ∀ k ∈ K', ax k ∈ T := fun k hk => (mem_filter.mp hk).2
  obtain ⟨i, hi, j, hj, sum⟩ : ∃ i ∈ K', ∃ j ∈ K', s = ax i + ax j := by
    by_contra! no
    have : #K' ≤ #Out := by
      refine card_le_card_of_injOn (fun k => s - ax k) (fun k hk => ?_) fun k _ l _ e =>
        ax_inj (sub_right_injective e)
      rcases cases _ (flip _ (inT k (mem_coe.mp hk))) with ⟨l, hl, e⟩ | h
      · exact (no k (mem_coe.mp hk) l hl (by rw [← e]; abel)).elim
      · exact mem_coe.mpr h
    omega
  have ij : i ≠ j := by
    rintro rfl
    apply ne
    refine forms_ext sp fun x hx => ?_
    have a := (mem_allForms hr sub sp).mp hp x hx
    have b := (mem_allForms hr sub sp).mp hq x hx
    have c := (mem_allForms hr sub sp).mp (mem_filter.mp (inT i hi)).1 x hx
    rw [sub_dotProduct, sum, add_dotProduct] at b ⊢
    rcases a with a | a <;> rcases c with c | c <;> rw [a, c] at b ⊢ <;> rcases b with b | b <;>
      first | (norm_num at b; done) | norm_num
  let K := (K'.erase i).erase j
  have size : #(extra P) ≤ #K := by
    have a := pred_card_le_card_erase (s := K') (a := i)
    have b := pred_card_le_card_erase (s := K'.erase i) (a := j)
    change _ ≤ #K at b
    omega
  have mK : ∀ k ∈ K, k ≠ j ∧ k ≠ i ∧ k ∈ K' := fun k hk =>
    ⟨(mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp (mem_erase.mp hk).2).2⟩
  have leaf : ∀ k ∈ K, s - ax k ∈ extra P ∨ -(s - ax k) ∈ extra P := by
    intro k hk
    obtain ⟨kj, ki, hk⟩ := mK k hk
    rcases cases _ (flip _ (inT k hk)) with ⟨l, hl, e⟩ | h
    · exfalso
      have := congrFun e k
      rw [sum] at this
      simp only [ax, Pi.sub_apply, Pi.add_apply] at this
      rw [Pi.single_eq_of_ne ki, Pi.single_eq_of_ne kj, Pi.single_eq_same] at this
      by_cases kl : k = l
      · rw [← kl, Pi.single_eq_same] at this
        exact sign_ne_zero (ysign k) (by linarith)
      · rw [Pi.single_eq_of_ne kl] at this
        exact sign_ne_zero (ysign k) (by linarith)
    · exact (mem_filter.mp h).2
  let φ : Fin r → Space r := fun k => if s - ax k ∈ extra P then s - ax k else -(s - ax k)
  have φ_cases : ∀ k, φ k = s - ax k ∨ φ k = -(s - ax k) := fun k => by
    simp only [φ]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have onto : K.image φ = extra P := by
    refine eq_of_subset_of_card_le (fun f hf => ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
      simp only [φ]; split
      · assumption
      · exact (leaf k hk).resolve_left ‹_›
    · rw [card_image_of_injOn]
      · exact size
      · intro k hk l hl e
        have a := one _ (flip _ (inT k (mK k (mem_coe.mp hk)).2.2))
        have b := one _ (flip _ (inT l (mK l (mem_coe.mp hl)).2.2))
        have : s - ax k = s - ax l ∨ s - ax k = -(s - ax l) := by
          have e : φ k = φ l := e
          rcases φ_cases k with c | c <;> rcases φ_cases l with d | d <;> rw [c, d] at e
          · exact Or.inl e
          · exact Or.inr e
          · exact Or.inr (by rw [← e, neg_neg])
          · exact Or.inl (neg_injective e)
        rcases this with h | h
        · exact ax_inj (sub_right_injective h)
        · rw [h, neg_dotProduct, b] at a; norm_num at a
  let σ : Space r := fun k => if k = i ∨ k = j then y k else -y k
  have form : ∀ k ∈ K, Pi.single i (σ i) + Pi.single j (σ j) + Pi.single k (σ k) = s - ax k := by
    intro k hk
    obtain ⟨kj, ki, -⟩ := mK k hk
    have a : σ i = y i := ite_eq_left (Or.inl rfl)
    have b : σ j = y j := ite_eq_left (Or.inr rfl)
    have c : σ k = -y k := ite_eq_right (not_or.mpr ⟨ki, kj⟩)
    rw [a, b, c, sum, Pi.single_neg, ← sub_eq_add_neg]
  refine ⟨i, j, σ, K, ij, fun h => (mK i h).2.1 rfl, fun h => (mK j h).1 rfl, fun k => ?_, fun f => ?_⟩
  · simp only [σ]; split
    · exact ysign k
    · exact (ysign k).opp
  · constructor
    · intro hf
      refine ⟨((mem_extra sp).mp hf).1.1, ?_⟩
      rw [← onto] at hf
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
      exact ⟨k, hk, by rw [form k hk]; exact φ_cases k⟩
    · rintro ⟨n, k, hk, e⟩
      rw [form k hk] at e
      rcases leaf k hk with h | h
      · have n' := ((mem_extra sp).mp h).1.1
        rwa [n.eq_of_neg n' e]
      · have n' := ((mem_extra sp).mp h).1.1
        rwa [n.eq_of_neg n' (by rw [neg_neg]; exact e.symm)]

/-- Five or more extra forms with a large spanning domain are a star. -/
theorem classification {F : Finset (Space r)} (hF : F ∈ families r)
    (large : 15*2^(r-1) ≤ 32*#(domain F)) (five : 5 ≤ #F) : ∃ i j s K, Star F i j s K := by
  have sp := hF.2
  have sub : F ⊆ extra (domain F) := fun f hf =>
    (mem_extra sp).mpr ⟨hF.1 f hf, fun x hx => (mem_filter.mp hx).2 f hf⟩
  have hr : 1 ≤ r := by
    by_contra h
    obtain rfl : r = 0 := by omega
    have : #F ≤ 1 := card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
    omega
  obtain ⟨i, j, s, K, h⟩ := star_of_many hr (filter_subset _ _) sp (five.trans (card_le_card sub)) large
  obtain ⟨K', -, h⟩ := h.mono sub
  exact ⟨i, j, s, K', h⟩

end SignProjection.Spanning
