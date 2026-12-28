module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # Edmonds' matroid intersection theorem for rank functions -/

namespace FiniteMath.SymmCount
open Finset

variable {σ : Type} [DecidableEq σ]

structure RankFn (r : Finset σ → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ X Y, X ⊆ Y → r X ≤ r Y
  submod : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y
  single : ∀ e, r {e} ≤ 1

namespace RankFn
variable {r : Finset σ → ℕ}

theorem insert_le (h : RankFn r) (e : σ) (X : Finset σ) : r (insert e X) ≤ r X + 1 := by
  have := h.submod {e} X
  have := h.single e
  rw [← insert_eq] at *
  omega

theorem le_card (h : RankFn r) (X : Finset σ) : r X ≤ X.card := by
  induction X using Finset.induction_on with
  | empty => simp [h.empty]
  | insert e X he ih => rw [card_insert_of_notMem he]; have := h.insert_le e X; omega

theorem union_le (h : RankFn r) (X Y : Finset σ) : r (X ∪ Y) ≤ r X + r Y := by
  have := h.submod X Y; omega

/-- A subset of an independent set is independent. -/
theorem indep_subset (h : RankFn r) {X Y : Finset σ} (hXY : X ⊆ Y) (hY : r Y = Y.card) :
    r X = X.card := by
  have h1 := h.union_le X (Y \ X)
  rw [union_sdiff_of_subset hXY, hY] at h1
  have h2 := h.le_card (Y \ X)
  rw [card_sdiff_of_subset hXY] at h2
  have := h.le_card X
  have := card_le_card hXY
  omega

/-- Elements that do not raise the rank one at a time do not raise it together. -/
theorem union_eq (h : RankFn r) (X Y : Finset σ) (hY : ∀ e ∈ Y, r (insert e X) = r X) :
    r (X ∪ Y) = r X := by
  induction Y using Finset.induction_on with
  | empty => simp
  | insert e Y he ih =>
    have h1 := ih fun f hf => hY f (mem_insert_of_mem hf)
    have h2 := h.submod (X ∪ Y) (insert e X)
    have h3 := hY e (mem_insert_self _ _)
    have h4 : X ∪ Y ∪ insert e X = X ∪ insert e Y := by ext x; simp only [mem_union, mem_insert]; tauto
    have h5 := h.mono X ((X ∪ Y) ∩ insert e X) (by
      intro x hx; simp [hx])
    have h6 := h.mono X (X ∪ insert e Y) subset_union_left
    rw [h4] at h2
    omega

theorem contract (h : RankFn r) (e : σ) (he : r {e} = 1) :
    RankFn fun X => r (insert e X) - 1 := by
  have pos : ∀ X, 1 ≤ r (insert e X) := fun X => by
    rw [← he]; exact h.mono _ _ (by simp)
  refine ⟨by simp [he], fun X Y hXY => ?_, fun X Y => ?_, fun f => ?_⟩
  · have := h.mono _ _ (insert_subset_insert e hXY); omega
  · have := h.submod (insert e X) (insert e Y)
    rw [← insert_union_distrib, ← insert_inter_distrib] at this
    have := pos X; have := pos Y; have := pos (X ∪ Y); have := pos (X ∩ Y)
    omega
  · have := h.insert_le f {e}
    rw [Finset.pair_comm] at this
    omega

end RankFn

/-- A lower bound on every sum of complementary ranks is attained by a common independent set. -/
theorem common_of_le (n : ℕ) : ∀ (E : Finset σ) (_ : E.card = n) (r₁ r₂ : Finset σ → ℕ)
    (_ : RankFn r₁) (_ : RankFn r₂) (k : ℕ), (∀ A ⊆ E, k ≤ r₁ A + r₂ (E \ A)) →
    ∃ I ⊆ E, I.card = k ∧ r₁ I = I.card ∧ r₂ I = I.card := by
  induction n with
  | zero =>
    intro E hE r₁ r₂ h₁ h₂ k hk
    obtain rfl := card_eq_zero.1 hE
    have := hk ∅ (by simp)
    simp only [h₁.empty, sdiff_self, bot_eq_empty, h₂.empty] at this
    exact ⟨∅, by simp, by simp; omega, by simp [h₁.empty], by simp [h₂.empty]⟩
  | succ n ih =>
    intro E hE r₁ r₂ h₁ h₂ k hk
    by_cases hz : ∃ e ∈ E, r₁ {e} = 1 ∧ r₂ {e} = 1
    · obtain ⟨e, he, e₁, e₂⟩ := hz
      have hc : (E.erase e).card = n := by rw [card_erase_of_mem he, hE]; rfl
      by_cases hd : ∀ A ⊆ E.erase e, k ≤ r₁ A + r₂ (E.erase e \ A)
      · obtain ⟨I, hI, h⟩ := ih _ hc r₁ r₂ h₁ h₂ k hd
        exact ⟨I, hI.trans (erase_subset _ _), h⟩
      push Not at hd
      obtain ⟨A, hA, hAk⟩ := hd
      have p₁ : ∀ X, 1 ≤ r₁ (insert e X) := fun X => by
        rw [← e₁]; exact h₁.mono _ _ (by simp)
      have p₂ : ∀ X, 1 ≤ r₂ (insert e X) := fun X => by
        rw [← e₂]; exact h₂.mono _ _ (by simp)
      have hk1 : ∀ C ⊆ E.erase e, k - 1 ≤ (r₁ (insert e C) - 1) +
          (r₂ (insert e (E.erase e \ C)) - 1) := by
        intro C hC
        by_contra hcon
        have q₁ := p₁ C
        have q₂ := p₂ (E.erase e \ C)
        have s₁ := h₁.submod A (insert e C)
        have s₂ := h₂.submod (E.erase e \ A) (insert e (E.erase e \ C))
        have neA : e ∉ A := fun h => (mem_erase.1 (hA h)).1 rfl
        have neC : e ∉ C := fun h => (mem_erase.1 (hC h)).1 rfl
        have m₁ := hk (A ∪ insert e C) (union_subset (hA.trans (erase_subset _ _))
          (insert_subset he (hC.trans (erase_subset _ _))))
        have m₂ := hk (A ∩ insert e C) (inter_subset_left.trans (hA.trans (erase_subset _ _)))
        have i₁ : E.erase e \ A ∩ insert e (E.erase e \ C) = E \ (A ∪ insert e C) := by
          ext x; simp only [mem_inter, mem_sdiff, mem_erase, mem_insert, mem_union]
          by_cases hx : x = e
          · subst hx; simp
          · simp [hx]; tauto
        have i₂ : E.erase e \ A ∪ insert e (E.erase e \ C) = E \ (A ∩ insert e C) := by
          ext x; simp only [mem_inter, mem_sdiff, mem_erase, mem_insert, mem_union]
          by_cases hx : x = e
          · subst hx; simp [neA, he]
          · simp [hx]; tauto
        rw [i₁, i₂] at s₂
        omega
      obtain ⟨I, hI, c, i₁, i₂⟩ := ih _ hc _ _ (h₁.contract e e₁) (h₂.contract e e₂) (k-1) hk1
      have neI : e ∉ I := fun h => (mem_erase.1 (hI h)).1 rfl
      have q₁ := p₁ I
      have q₂ := p₂ I
      by_cases k0 : k = 0
      · exact ⟨∅, by simp, by simp [k0], by simp [h₁.empty], by simp [h₂.empty]⟩
      refine ⟨insert e I, insert_subset he (hI.trans (erase_subset _ _)), ?_, ?_, ?_⟩ <;>
        rw [card_insert_of_notMem neI] <;> omega
    · push Not at hz
      have ha := hk (E.filter fun e => r₁ {e} = 0) (filter_subset _ _)
      have z₁ : r₁ (E.filter fun e => r₁ {e} = 0) = 0 := by
        have := h₁.union_eq ∅ (E.filter fun e => r₁ {e} = 0) (by
          intro e he; rw [h₁.empty]; simpa using (mem_filter.1 he).2)
        rwa [empty_union, h₁.empty] at this
      have z₂ : r₂ (E \ E.filter fun e => r₁ {e} = 0) = 0 := by
        have := h₂.union_eq ∅ (E \ E.filter fun e => r₁ {e} = 0) (by
          intro e he
          simp only [mem_sdiff, mem_filter, not_and] at he
          have a := hz e he.1 (by have := h₁.single e; have := he.2 he.1; omega)
          have := h₂.single e
          simp [h₂.empty]; omega)
        rwa [empty_union, h₂.empty] at this
      rw [z₁, z₂] at ha
      exact ⟨∅, by simp, by simp; omega, by simp [h₁.empty], by simp [h₂.empty]⟩

/-- Edmonds' theorem: a common independent set with a matching pair of ranks. -/
theorem edmonds [Fintype σ] (r₁ r₂ : Finset σ → ℕ) (h₁ : RankFn r₁) (h₂ : RankFn r₂) :
    ∃ I A : Finset σ, r₁ I = I.card ∧ r₂ I = I.card ∧ I.card = r₁ A + r₂ Aᶜ := by
  obtain ⟨A, -, hA⟩ := exists_min_image (univ : Finset (Finset σ)) (fun A => r₁ A + r₂ Aᶜ)
    ⟨∅, mem_univ _⟩
  obtain ⟨I, -, c, i₁, i₂⟩ := common_of_le _ univ rfl r₁ r₂ h₁ h₂ (r₁ A + r₂ Aᶜ)
    (fun B _ => by rw [← compl_eq_univ_sdiff]; exact hA B (mem_univ _))
  exact ⟨I, A, i₁, i₂, c⟩

/-- One side of the structure lemma, for the rank function alone. -/
theorem extend [Fintype σ] (r : Finset σ → ℕ) (h : RankFn r) (T S : Finset σ)
    (hT : r T = T.card) (hS : r S = (T ∩ S).card) :
    ∃ D : Finset σ, D ⊆ Sᶜ \ T ∧ T.card + D.card = r univ ∧ r (T ∪ D) = r univ ∧
      r (S ∪ (T ∪ D)) = r univ ∧
      ∀ c ∈ (T ∪ D) \ S, r (S ∪ (T ∪ D).erase c) < r univ := by
  let F := (univ : Finset (Finset σ)).filter fun D => D ⊆ Sᶜ \ T ∧ r (S ∪ (T ∪ D)) = T.card + D.card
  have h0 : r (S ∪ T) = T.card := by
    have a := h.submod T S
    have b := h.indep_subset inter_subset_left hT (X := T ∩ S)
    have c := h.mono T (S ∪ T) subset_union_right
    rw [union_comm T S] at a
    omega
  have hF : F.Nonempty := ⟨∅, by simp [F, h0]⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image F card hF
  simp only [F, mem_filter, mem_univ, true_and] at hD hmax
  have dTD : Disjoint T D := by
    rw [disjoint_left]; intro x hx hxD; exact (mem_sdiff.1 (hD.1 hxD)).2 hx
  have full : r (S ∪ (T ∪ D)) = r univ := by
    have : r (S ∪ (T ∪ D) ∪ univ) = r (S ∪ (T ∪ D)) := by
      refine h.union_eq _ _ fun e _ => ?_
      by_contra hne
      have a := h.insert_le e (S ∪ (T ∪ D))
      have b := h.mono _ _ (subset_insert e (S ∪ (T ∪ D)))
      have he : e ∉ S ∪ (T ∪ D) := fun he => hne (by rw [insert_eq_of_mem he])
      simp only [mem_union, not_or] at he
      have e1 : insert e (S ∪ (T ∪ D)) = S ∪ (T ∪ insert e D) := by ext x; simp only [mem_union, mem_insert]; tauto
      have := hmax (insert e D) ⟨insert_subset (by simp [he.1, he.2.1]) hD.1, by
        rw [card_insert_of_notMem he.2.2, ← e1]; omega⟩
      rw [card_insert_of_notMem he.2.2] at this
      omega
    rw [← this, union_eq_right.2 (subset_univ _)]
  have inter : (T ∪ D) ∩ S = T ∩ S := by
    ext x; simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd h2 (mem_compl.1 (mem_sdiff.1 (hD.1 h1)).1)
    · tauto
  refine ⟨D, hD.1, by omega, ?_, full, ?_⟩
  · have a := h.submod (T ∪ D) S
    rw [inter, h.indep_subset inter_subset_left hT, union_comm (T ∪ D) S] at a
    have := h.mono (T ∪ D) univ (subset_univ _)
    omega
  · intro c hc
    have hc' := mem_sdiff.1 hc
    have e1 : S ∪ (T ∪ D).erase c = S ∪ (((T ∪ D) \ S).erase c) := by
      ext x; simp only [mem_union, mem_erase, mem_sdiff]; tauto
    rw [e1]
    have a := h.union_le S (((T ∪ D) \ S).erase c)
    have b := h.le_card (((T ∪ D) \ S).erase c)
    rw [card_erase_of_mem hc] at b
    have e2 := card_sdiff_add_card_inter (T ∪ D) S
    rw [inter, card_union_of_disjoint dTD] at e2
    have : 0 < ((T ∪ D) \ S).card := card_pos.2 ⟨c, hc⟩
    omega

end FiniteMath.SymmCount
