module

public import Review.BallsAlgorithmProof.Defs

@[expose] public section

/-! The recursion over the lines counts the assignments. -/

noncomputable section
namespace BallsAlg
open Finset
open scoped Classical

variable {a : ℕ}

lemma hist_snoc {l : ℕ} (σ : Fin l → Fin a) (s t : Fin a) :
    #{i | Fin.snoc (α := fun _ => Fin a) σ s i = t} = #{i | σ i = t} + if s = t then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp

theorem ways_eq : ∀ (l : ℕ) (A : Fin l → Finset (Fin a)) (u : Fin a → ℕ),
    ways l A u = #{τ : Fin l → Fin a | (∀ i, τ i ∈ A i) ∧ ∀ s, #{i | τ i = s} = u s}
  | 0, A, u => by
    unfold ways
    by_cases h : u = 0
    · rw [ite_eq_left h, h]; symm
      rw [filter_true_of_mem]
      · simp
      · intro τ _; exact ⟨fun i => i.elim0, fun s => by simp⟩
    · rw [ite_eq_right h]; symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro τ _ h2
      apply h; funext s; have := h2.2 s; simpa using this.symm
  | l + 1, A, u => by
    unfold ways
    have h1 : #{τ : Fin (l + 1) → Fin a | (∀ i, τ i ∈ A i) ∧ ∀ s, #{i | τ i = s} = u s} =
        #((A (Fin.last l)).sigma fun s => univ.filter fun σ : Fin l → Fin a =>
          (∀ i, σ i ∈ A i.castSucc) ∧ ∀ t, #{i | σ i = t} + (if s = t then 1 else 0) = u t) := by
      refine card_nbij' (fun τ => ⟨τ (Fin.last l), fun i => τ i.castSucc⟩) (fun p => Fin.snoc (α := fun _ => Fin a) p.2 p.1) ?_ ?_ ?_ ?_
      · intro τ hτ
        have h := (mem_filter.1 hτ).2
        refine mem_sigma.2 ⟨h.1 _, mem_filter.2 ⟨mem_univ _, fun i => h.1 _, fun t => ?_⟩⟩
        rw [← h.2 t, ← hist_snoc]
        congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
        rw [show (Fin.snoc (α := fun _ => Fin a) (fun i => τ i.castSucc) (τ (Fin.last l))) = τ from Fin.snoc_init_self τ]
      · rintro ⟨s, σ⟩ hp
        have h := mem_sigma.1 hp
        have h2 := (mem_filter.1 h.2).2
        refine mem_filter.2 ⟨mem_univ _, fun i => ?_, fun t => ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using h.1
          · simpa using h2.1 i
        · rw [hist_snoc]; exact h2.2 t
      · intro τ _; exact Fin.snoc_init_self τ
      · rintro ⟨s, σ⟩ _; simp
    rw [h1, card_sigma]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : 0 < u s
    · rw [ite_eq_left hs, ways_eq l]
      congr 1; ext σ; simp only [mem_filter, mem_univ, true_and]
      refine and_congr_right fun _ => forall_congr' fun t => ?_
      by_cases h : s = t
      · subst h; simp; omega
      · simp [h, Function.update_of_ne (Ne.symm h)]
    · rw [ite_eq_right hs]; symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro σ _ h2
      have := h2.2 s
      simp at this; omega

end BallsAlg
