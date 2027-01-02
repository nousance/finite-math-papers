module

public import Review.SymmLawsGroupProof.Blocks

@[expose] public section

/-! # Free positions against the leading term -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

theorem upper_card (n : ℕ) : (univ.filter fun e : Fin n × Fin n => e.1 < e.2).card = n.choose 2 := by
  rw [← card_pairs, Fintype.card_subtype]

theorem hub_card (a m : ℕ) :
    (univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card -
      (univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.1.1 < a).card ≤ m.choose 2 := by
  have h1 := card_filter_add_card_filter_not (s := univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2) (p := fun e => e.1.1 < a)
  rw [filter_filter] at h1
  have h2 : ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).filter fun e => ¬ e.1.1 < a).card ≤ m.choose 2 := by
    rw [← upper_card m]
    refine le_trans (card_le_card (t := (univ.filter fun e : Fin m × Fin m => e.1 < e.2).image
      fun e => (Fin.natAdd a e.1, Fin.natAdd a e.2)) ?_) card_image_le
    rintro ⟨i, j⟩ he
    simp only [mem_filter, mem_univ, true_and, not_lt] at he
    obtain ⟨h3, h4⟩ := he
    have h3v : i.1 < j.1 := h3
    refine mem_image.2 ⟨(⟨i.1-a, by omega⟩, ⟨j.1-a, by omega⟩), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [Fin.lt_def]; omega
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp <;> omega
  omega

theorem block_card (a m : ℕ) :
    a.choose 2 ≤ (univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.2.1 < a).card := by
  rw [← upper_card a, ← card_image_of_injective (s := univ.filter fun e : Fin a × Fin a => e.1 < e.2)
    (f := fun e => (Fin.castAdd m e.1, Fin.castAdd m e.2)) (fun x y h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castAdd_injective _ _ h.1) (Fin.castAdd_injective _ _ h.2))]
  refine card_le_card fun e he => ?_
  obtain ⟨e', h1, rfl⟩ := mem_image.1 he
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2, e'.2.2⟩

/-- Second branch: the prescribed positions number at most `M - F + n(h+1)`. -/
theorem hub_lead {a m h n t : ℕ} (hn : n = a + m) (ht : t = 2*a + h) (hm : a + h ≤ m)
    (hc : (t:ℝ)^2/2 ≤ (n:ℝ)*t/2 - (t:ℝ)^2/8) :
    (((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card : ℝ) -
        ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.1.1 < a).card : ℕ)) ≤
      (n:ℝ)*(n-1)/2 - lead n t + n*(h+1) := by
  have h1 := hub_card a m
  have h2 : ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card : ℝ) ≤
      (m.choose 2 : ℕ) + ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.1.1 < a).card : ℕ) := by
    exact_mod_cast (by omega)
  rw [choose_real] at h2
  unfold lead
  rw [max_eq_right hc]
  have hnr : (n:ℝ) = a + m := by rw [hn]; push_cast; rfl
  have htr : (t:ℝ) = 2*a+h := by rw [ht]; push_cast; rfl
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have : (n:ℝ)*t/2 - (t:ℝ)^2/8 = n*a + n*h/2 - a^2/2 - a*h/2 - h^2/8 := by rw [htr]; ring
  rw [this, hnr]
  nlinarith [mul_nonneg a0 h0, mul_nonneg m0 h0]

/-- First branch: the prescribed positions number at most `M - F + n(h+1)`. -/
theorem block_lead {a m h n t : ℕ} (hn : n = a + m) (ht : t = a + h) (htn : t ≤ n)
    (hc : (n:ℝ)*t/2 - (t:ℝ)^2/8 ≤ (t:ℝ)^2/2) :
    (((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card : ℝ) -
        ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.2.1 < a).card : ℕ)) ≤
      (n:ℝ)*(n-1)/2 - lead n t + n*(h+1) := by
  have h1 : ((a.choose 2 : ℕ):ℝ) ≤ _ := Nat.cast_le.2 (block_card a m)
  rw [choose_real] at h1
  rw [upper_card, ← hn, choose_real]
  unfold lead
  rw [max_eq_left hc]
  have htr : (t:ℝ) = a+h := by rw [ht]; push_cast; rfl
  have nt : (a:ℝ)+h ≤ n := by rw [← htr]; exact_mod_cast htn
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have : (t:ℝ)^2/2 - a*(a-1)/2 ≤ n*(h+1) := by rw [htr]; nlinarith
  subst hn
  linarith

end FiniteMath.SymmLaws
