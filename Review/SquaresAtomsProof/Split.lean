module

public import Review.SquaresAtomsProof.Column
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Congruences in some columns, margins paid by the others -/

noncomputable section
namespace SquaresAt
open Finset
open scoped Classical

variable {n q : ℕ}

/-- The probability of one word. -/
def wt (p : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i then p else 1 - p

lemma wt_nonneg {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : Fin n → Bool) : 0 ≤ wt p x := prod_nonneg fun i _ => by split_ifs <;> linarith

/-- The columns c k have weight d, the row sums are e and all columns have the inner product t with v. The
first M columns pay for the congruence, the other M' for the row sums. -/
theorem split_bound {M M' d : ℕ} {p A U : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (v : Fin n → ZMod q) (t : ZMod q) (e : Fin n → ℕ) (hA : atomw p v t d ≤ A) (U0 : 0 ≤ U)
    (hU : ∀ e' : Fin n → ℕ, ∑ y : Fin M' → Fin n → Bool, (if (∀ k, #{i | y k i = true} = d) ∧ ∀ i, #{k | y k i = true} = e' i then ∏ k, wt p (y k) else 0) ≤ U) :
    ∑ c : Fin (M + M') → Fin n → Bool, (if (∀ k, #{i | c k i = true} = d) ∧ (∀ i, #{k | c k i = true} = e i) ∧ ∀ k, ∑ i, (if c k i then v i else 0) = t
      then ∏ k, wt p (c k) else 0) ≤ A ^ M * U := by
  let g : (Fin n → Bool) → ℝ := fun x => if (∑ i, (if x i then v i else 0) = t ∧ #{i | x i = true} = d) then wt p x else 0
  have g0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; split_ifs
    · exact wt_nonneg p0 p1 x
    · exact le_rfl
  have gs : ∑ x, g x = atomw p v t d := rfl
  have a0 : 0 ≤ atomw p v t d := gs ▸ sum_nonneg fun x _ => g0 x
  have pw : ∑ x : Fin M → Fin n → Bool, ∏ k, g (x k) = (atomw p v t d) ^ M := by
    rw [← gs]
    have := sum_pow' (univ : Finset (Fin n → Bool)) g M
    rw [this]
    exact (sum_congr (by ext; simp) fun _ _ => rfl)
  have pt : ∀ (x : Fin M → Fin n → Bool) (y : Fin M' → Fin n → Bool),
      (if (∀ k, #{i | Fin.append x y k i = true} = d) ∧ (∀ i, #{k | Fin.append x y k i = true} = e i) ∧ ∀ k, ∑ i, (if Fin.append x y k i then v i else 0) = t
        then ∏ k, wt p (Fin.append x y k) else 0) ≤
      (∏ k, g (x k)) * (if (∀ k, #{i | y k i = true} = d) ∧ ∀ i, #{k | y k i = true} = e i - #{k | x k i = true} then ∏ k, wt p (y k) else 0) := by
    intro x y
    by_cases h : (∀ k, #{i | Fin.append x y k i = true} = d) ∧ (∀ i, #{k | Fin.append x y k i = true} = e i) ∧ ∀ k, ∑ i, (if Fin.append x y k i then v i else 0) = t
    · rw [ite_eq_left h]
      obtain ⟨h1, h2, h3⟩ := h
      have x1 : ∀ k, g (x k) = wt p (x k) := by
        intro k
        have a1 := h1 (Fin.castAdd M' k)
        have a3 := h3 (Fin.castAdd M' k)
        simp only [Fin.append_left] at a1 a3
        exact ite_eq_left ⟨a3, a1⟩
      have y1 : ∀ k, #{i | y k i = true} = d := by
        intro k
        have a1 := h1 (Fin.natAdd M k)
        simp only [Fin.append_right] at a1
        exact a1
      have y2 : ∀ i, #{k | y k i = true} = e i - #{k | x k i = true} := by
        intro i
        have a2 := h2 i
        rw [card_filter, Fin.sum_univ_add] at a2
        simp only [Fin.append_left, Fin.append_right] at a2
        rw [card_filter, card_filter]
        omega
      rw [ite_eq_left ⟨y1, y2⟩]
      simp only [x1]
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      exact le_rfl
    · rw [ite_eq_right h]
      refine mul_nonneg (prod_nonneg fun k _ => g0 _) ?_
      split_ifs
      · exact prod_nonneg fun k _ => wt_nonneg p0 p1 _
      · exact le_rfl
  have split : ∀ F : (Fin (M + M') → Fin n → Bool) → ℝ, ∑ c, F c = ∑ x : Fin M → Fin n → Bool, ∑ y : Fin M' → Fin n → Bool, F (Fin.append x y) := by
    intro F
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.appendEquiv M M') _ _ fun r => rfl).symm
  rw [split]
  calc _ ≤ ∑ x : Fin M → Fin n → Bool, ∑ y : Fin M' → Fin n → Bool, (∏ k, g (x k)) *
          (if (∀ k, #{i | y k i = true} = d) ∧ ∀ i, #{k | y k i = true} = e i - #{k | x k i = true} then ∏ k, wt p (y k) else 0) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => pt x y
    _ ≤ ∑ x : Fin M → Fin n → Bool, (∏ k, g (x k)) * U := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hU _) (prod_nonneg fun k _ => g0 _)
    _ = (atomw p v t d) ^ M * U := by rw [← sum_mul, pw]
    _ ≤ _ := by gcongr

end SquaresAt
