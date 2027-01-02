module

public import Review.ExpansionTermsProof.Forms

@[expose] public section

/-! # The table of two forms -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsCounts

open Finset
open scoped Classical

variable {m : ℕ}

/-- The same numbers in the rationals. -/
def Dq (l : ℕ) (s : ℤ) : ℚ :=
  if (l + s) % 2 = 0 ∧ 0 ≤ l + s then (l.choose ((l + s) / 2).toNat : ℚ) / 2 ^ l else 0

def jointq (u v h : ℕ) : ℚ := ∑ s ∈ Icc (-(h : ℤ)) h,
  Dq h s * (Dq (u - h) (1 - s) + Dq (u - h) (-1 - s)) * (Dq (v - h) (1 - s) + Dq (v - h) (-1 - s))

theorem cast_Dq (l : ℕ) (s : ℤ) : (Dq l s : ℝ) = D l s := by
  rw [Dq, D]
  by_cases h : ((l : ℤ) + s) % 2 = 0 ∧ 0 ≤ (l : ℤ) + s
  · rw [ite_eq_left h, ite_eq_left ⟨Int.even_iff.mpr h.1, h.2⟩]
    push_cast
    rfl
  · rw [ite_eq_right h, ite_eq_right (by rwa [Int.even_iff])]
    exact Rat.cast_zero

theorem joint_cast (A B : Finset (Fin m)) :
    joint A B = (jointq A.card B.card (A ∩ B).card : ℝ) := by
  rw [joint_eq, jointq, Rat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  push_cast
  simp only [cast_Dq, T]

theorem values : [jointq 3 3 0, jointq 3 3 1, jointq 3 3 2] = [9/16, 9/16, 5/8] ∧
    [jointq 3 5 0, jointq 3 5 1, jointq 3 5 2, jointq 3 5 3] = [15/32, 15/32, 1/2, 9/16] ∧
    [jointq 5 5 0, jointq 5 5 1, jointq 5 5 2, jointq 5 5 3, jointq 5 5 4] =
      [25/64, 25/64, 13/32, 7/16, 1/2] := by
  decide +kernel

theorem table_two (A B : Finset (Fin m)) (hne : A ≠ B)
    (h : (A.card, B.card) ∈ ({(3, 3), (3, 5), (5, 5)} : Finset (ℕ × ℕ))) :
    (entries A.card B.card)[(A ∩ B).card]? = some (joint A B) := by
  have hlt : (A ∩ B).card < A.card ∨ A.card < B.card := by
    rcases (card_le_card (inter_subset_left : A ∩ B ⊆ A)).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · have h2 : A ⊆ B := inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h1.ge)
      exact Or.inr (card_lt_card (h2.ssubset_of_ne hne))
  have hle : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  rw [joint_cast]
  obtain ⟨v1, v2, v3⟩ := values
  simp only [List.cons.injEq, and_true] at v1 v2 v3
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
  generalize (A ∩ B).card = t at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hlt ⊢ <;> rw [h1] at hle <;>
    (have ht : t ≤ 4 := by omega) <;> interval_cases t <;> simp_all [entries]

theorem joint_comm (A B : Finset (Fin m)) : joint A B = joint B A := by
  rw [joint, joint]
  simp only [and_comm]

theorem survivors_two (A B : Finset (Fin m)) (hne : A ≠ B)
    (hA : A.card = 3 ∨ A.card = 5) (hB : B.card = 3 ∨ B.card = 5) :
    23/40 < joint A B ↔ A.card = 3 ∧ B.card = 3 ∧ (A ∩ B).card = 2 := by
  have key (A B : Finset (Fin m)) (hne : A ≠ B)
      (h : (A.card, B.card) ∈ ({(3, 3), (3, 5), (5, 5)} : Finset (ℕ × ℕ))) :
      23/40 < joint A B ↔ A.card = 3 ∧ B.card = 3 ∧ (A ∩ B).card = 2 := by
    have ht := table_two A B hne h
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
    obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp ht
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, entries] at hlt hv ⊢ <;>
      generalize (A ∩ B).card = t at * <;> simp only [List.length_cons, List.length_nil] at hlt <;>
      interval_cases t <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hv <;>
      rw [← hv] <;> norm_num
  rcases hA with h1 | h1 <;> rcases hB with h2 | h2
  · exact key A B hne (by simp [h1, h2])
  · exact key A B hne (by simp [h1, h2])
  · rw [joint_comm, key B A hne.symm (by simp [h1, h2])]
    simp [h1, h2]
  · exact key A B hne (by simp [h1, h2])

end FiniteMath.Verification.ExpansionTermsCounts
end
