module

public import Review.SymmFixedNamingProof.Fibres
public import Review.SymmFixedNamingProof.Budget
public import Review.SymmFixedNamingProof.Trade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Inner and trade naming need exponentially many subspaces -/

@[expose] public section

namespace FiniteMath.Verification.SymmFixedNaming

open Module FiniteMath.Verification.SymmFixedFibres FiniteMath.Verification.SymmFixedBudget

variable {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι] {t : ℕ}

/-- Naming only large cube sets already exceeds the fixed-field budget. -/
theorem many_names (S : ι → Submodule F (Fin t → F))
    (ht : 4 * Real.logb 2 (Fintype.card F) ≤ t)
    (name : ∀ P : Finset (Fin t → Bool), 2 ^ t ≤ P.card ^ 2 →
      ∃ i, t ≤ 3 * finrank F (S i) ∧
        finrank F (S i) ≤ finrank F ↥(S i ⊓ dir F P) + ⌊epsilon (Fintype.card F) * t⌋₊) :
    2 ^ (t * t) ≤ Fintype.card ι ^ 24 ∧
      (2 : ℝ) ^ (epsilon (Fintype.card F) * (t : ℝ) ^ 2) < Fintype.card ι := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hp := (parameters hq rfl (e := ⌊epsilon (Fintype.card F) * t⌋₊) rfl
    (floor_lower hq ht)).1
  rw [two_mul, pow_add] at hp
  exact (fixed_prime S rfl ht rfl rfl (cover_of_naming S hp name)).2

/-- The two real inner-naming inequalities force a catalogue larger than the budget. -/
theorem inner_obstruction (S : ι → Submodule F (Fin t → F))
    (ht : 4 * Real.logb 2 (Fintype.card F) ≤ t)
    (name : ∀ P : Finset (Fin t → Bool), P.Nonempty → ∃ i,
      Real.logb 2 P.card - epsilon (Fintype.card F) * t ≤ finrank F (S i) ∧
      (finrank F (S i) : ℝ) - finrank F ↥(S i ⊓ dir F P) ≤ epsilon (Fintype.card F) * t) :
    2 ^ (t * t) ≤ Fintype.card ι ^ 24 ∧
      (2 : ℝ) ^ (epsilon (Fintype.card F) * (t : ℝ) ^ 2) < Fintype.card ι := by
  apply many_names S ht
  intro P hP
  have hn : P.Nonempty := by
    rw [← Finset.card_pos]
    by_contra! h
    have hz : P.card = 0 := by omega
    simp [hz] at hP
  obtain ⟨i, hi, he⟩ := name P hn
  refine ⟨i, ?_, ?_⟩
  · have hP' : (2 : ℝ) ^ t ≤ (P.card : ℝ) ^ 2 := by exact_mod_cast hP
    have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
      (by positivity) hP'
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
    push_cast at hl
    have hu : epsilon (Fintype.card F) ≤ 1 / 48 := by
      unfold epsilon
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [log_lower (Fintype.one_lt_card (α := F))]
    suffices (t : ℝ) ≤ 3 * finrank F (S i) by exact_mod_cast this
    linarith only [hl, hi, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg t),
      Nat.cast_nonneg (α := ℝ) t]
  · apply Nat.le_of_lt_succ
    suffices (finrank F (S i) : ℝ) < finrank F ↥(S i ⊓ dir F P) +
        (⌊epsilon (Fintype.card F) * t⌋₊ : ℝ) + 1 by exact_mod_cast this
    linarith only [he, Nat.lt_floor_add_one (epsilon (Fintype.card F) * t)]

/-- Trade naming with tolerance ε/2 already exceeds the larger budget at ε. -/
theorem trade_obstruction (S : ι → Submodule F (Fin t → F))
    (ht : 4 * Real.logb 2 (Fintype.card F) ≤ t)
    (name : ∀ σ : ℝ, 0 ≤ σ → σ ≤ t → ∀ X Y : Finset (Fin t → Bool),
      (2 : ℝ) ^ σ ≤ X.card → (2 : ℝ) ^ σ ≤ Y.card → ∃ i j,
      min (finrank F (S i) : ℝ) (finrank F (S j) : ℝ) -
        2 * (((finrank F (S i) : ℝ) - finrank F ↥(S i ⊓ dir F X)) +
          ((finrank F (S j) : ℝ) - finrank F ↥(S j ⊓ dir F Y))) ≥
        σ - epsilon (Fintype.card F) / 2 * t) :
    2 ^ (t * t) ≤ Fintype.card ι ^ 24 ∧
      (2 : ℝ) ^ (epsilon (Fintype.card F) * (t : ℝ) ^ 2) < Fintype.card ι := by
  exact many_names S ht (trade_names S ht name)

end FiniteMath.Verification.SymmFixedNaming
