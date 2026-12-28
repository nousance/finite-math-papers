module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Raising the precisions one at a time

The combinatorics of Section 7. The coordinates are raised in turn, and an increase
is accepted when it preserves a property Sp. -/

namespace MarginGood
open Finset

variable {r : ℕ}

/-- The profile at which the increase of coordinate l was tried. -/
def tried (L : ℕ) (t : Fin r → ℕ) (l : Fin r) : Fin r → ℕ :=
  fun i => if i < l then t i else if i = l then t l + 1 else L

/-- One of the three cases of Section 7 occurs. -/
theorem climb (Sp Gd : (Fin r → ℕ) → Prop) (L T : ℕ) (h1 : Sp fun _ => L) (h2 : Gd fun _ => L)
    (h3 : r * L < T) :
    (∃ (t : Fin r → ℕ) (j : Fin r), (∀ l, L ≤ t l) ∧ Sp t ∧ Gd t ∧ Sp (Function.update t j (t j + 1)) ∧
      ¬ Gd (Function.update t j (t j + 1)) ∧ ∑ l, t l < T) ∨
    (∃ t : Fin r → ℕ, (∀ l, L ≤ t l) ∧ Sp t ∧ Gd t ∧ ∑ l, t l = T) ∨
    ∃ t : Fin r → ℕ, (∀ l, L ≤ t l) ∧ Sp t ∧ Gd t ∧ ∑ l, t l < T ∧ ∀ l, ¬ Sp (tried L t l) := by
  have main : ∀ (N j : ℕ) (t : Fin r → ℕ), (r - j) + (T - ∑ l, t l) ≤ N → j ≤ r → (∀ l, L ≤ t l) →
      (∀ l : Fin r, j < l → t l = L) → Sp t → Gd t → ∑ l, t l < T →
      (∀ l : Fin r, l.val < j → ¬ Sp (tried L t l)) →
    (∃ (t : Fin r → ℕ) (j : Fin r), (∀ l, L ≤ t l) ∧ Sp t ∧ Gd t ∧ Sp (Function.update t j (t j + 1)) ∧
      ¬ Gd (Function.update t j (t j + 1)) ∧ ∑ l, t l < T) ∨
    (∃ t : Fin r → ℕ, (∀ l, L ≤ t l) ∧ Sp t ∧ Gd t ∧ ∑ l, t l = T) ∨
    ∃ t : Fin r → ℕ, (∀ l, L ≤ t l) ∧ Sp t ∧ Gd t ∧ ∑ l, t l < T ∧ ∀ l, ¬ Sp (tried L t l) := by
    intro N
    induction N with
    | zero => intro j t hN _ _ _ _ _ hT _; omega
    | succ N ih =>
      intro j t hN hj low high sp gd hT done
      rcases hj.lt_or_eq with hj | rfl
      · set J : Fin r := ⟨j, hj⟩ with hJ
        set t' := Function.update t J (t J + 1) with ht'
        have e : tried L t J = t' := by
          funext i
          simp only [tried, ht', Function.update_apply]
          rcases lt_trichotomy i J with h | h | h
          · simp [h, h.ne]
          · simp [h]
          · simp [h.ne', not_lt.2 h.le, high i h]
        have sum' : ∑ l, t' l = ∑ l, t l + 1 := by
          rw [ht', ← add_sum_erase _ _ (mem_univ J), ← add_sum_erase _ t (mem_univ J), Function.update_self]
          have : ∑ x ∈ univ.erase J, Function.update t J (t J + 1) x = ∑ x ∈ univ.erase J, t x :=
            sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _
          omega
        by_cases hs : Sp t'
        · by_cases hg : Gd t'
          · have low' : ∀ l, L ≤ t' l := by
              intro l; rw [ht', Function.update_apply]; split_ifs with h
              · exact (low J).trans (Nat.le_succ _)
              · exact low l
            by_cases hT' : ∑ l, t' l = T
            · exact Or.inr (Or.inl ⟨t', low', hs, hg, hT'⟩)
            · refine ih j t' (by omega) hj.le low' ?_ hs hg (by omega) ?_
              · intro l hl
                have : l ≠ J := by rintro rfl; simp [hJ] at hl
                rw [ht', Function.update_of_ne this]; exact high l hl
              · intro l hl
                have : tried L t' l = tried L t l := by
                  funext i
                  have lJ : l ≠ J := by rintro rfl; simp [hJ] at hl
                  simp only [tried, ht', Function.update_of_ne lJ]
                  split_ifs with h h'
                  · have : i ≠ J := by
                      rintro rfl
                      have : J.val < l.val := h
                      simp [hJ] at this; omega
                    rw [Function.update_of_ne this]
                  · rfl
                  · rfl
                rw [this]; exact done l hl
          · exact Or.inl ⟨t, J, low, sp, gd, hs, hg, hT⟩
        · refine ih (j + 1) t (by omega) hj low (fun l hl => high l (by omega)) sp gd hT ?_
          intro l hl
          rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
          · exact done l h
          · have : l = J := Fin.ext h
            rw [this, e]; exact hs
      · exact Or.inr (Or.inr ⟨t, low, sp, gd, hT, fun l => done l l.2⟩)
  exact main _ 0 (fun _ => L) le_rfl (Nat.zero_le _) (fun _ => le_rfl) (fun _ _ => rfl) h1 h2 (by simpa using h3)
    fun l hl => absurd hl (Nat.not_lt_zero _)

end MarginGood
