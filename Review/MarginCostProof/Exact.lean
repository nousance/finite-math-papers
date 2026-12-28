module

public import Review.MarginCostProof.Newton
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Binary tables with prescribed line sums: an exact lower bound

Give all M rows the same sum. Expose one row at a time. The mean of the next
row sum, under independent bits with the remaining column proportions, is
exactly the required one. The estimate for one row therefore applies M times. -/

noncomputable section
namespace MarginCost
open Finset Polynomial
open scoped Classical

/-- Prescribed row sums r and column sums t of a binary table. -/
def HasSums {M n : ℕ} (Y : Fin M → Fin n → Bool) (r : Fin M → ℕ) (t : Fin n → ℕ) : Prop :=
  (∀ i, ∑ j, (Y i j).toNat = r i) ∧ ∀ j, ∑ i, (Y i j).toNat = t j

/-- The number of tables with all row sums a and column sums t. -/
def count {n : ℕ} (M a : ℕ) (t : Fin n → ℕ) : ℝ :=
  ∑ Y : Fin M → Fin n → Bool, if HasSums Y (fun _ => a) t then 1 else 0

lemma gen_coeff {n : ℕ} (u v : Fin n → ℝ) (k : ℕ) :
    (gen u v).coeff k =
      ∑ x : Fin n → Bool, if ∑ j, (x j).toNat = k then ∏ j, (if x j then v j else u j) else 0 := by
  have e : gen u v = ∑ x : Fin n → Bool,
      C (∏ j, (if x j then v j else u j)) * X ^ (∑ j, (x j).toNat) := by
    unfold gen
    have := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
      (fun j b => (if b then C (v j) * X else C (u j) : ℝ[X])))
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at this
    rw [show (∏ j, (C (u j) + C (v j) * X)) = ∏ j, (C (v j) * X + C (u j)) from
      prod_congr rfl fun _ _ => add_comm _ _, this]
    apply sum_congr rfl
    intro x _
    rw [map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    cases x j <;> simp
  rw [e, finsetSum_coeff]
  apply sum_congr rfl
  intro x _
  rw [coeff_C_mul_X_pow]
  by_cases h : ∑ j, (x j).toNat = k
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h]

lemma count_succ {n : ℕ} (M a : ℕ) (t : Fin n → ℕ) :
    count (M + 1) a t = ∑ x : Fin n → Bool, if ∑ j, (x j).toNat = a then
      ∑ Y : Fin M → Fin n → Bool, (if (∀ i, ∑ j, (Y i j).toNat = a) ∧
        ∀ j, (x j).toNat + ∑ i, (Y i j).toNat = t j then 1 else 0) else 0 := by
  unfold count
  rw [← (Fin.insertNthEquiv (fun _ => Fin n → Bool) 0).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  split_ifs with h
  · apply sum_congr rfl
    intro Y _
    simp [HasSums, Fin.sum_univ_succ, Fin.forall_fin_succ, h]
  · apply sum_eq_zero
    intro Y _
    simp [HasSums, Fin.forall_fin_succ, h]

lemma choose_split_one (M t : ℕ) (ht : 1 ≤ t) :
    ((M + 1).choose t : ℝ) * (t / (M + 1 : ℕ)) = M.choose (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have := Nat.add_one_mul_choose_eq M s
  have h : ((M + 1 : ℕ) : ℝ) * M.choose s = (M + 1).choose (s + 1) * (s + 1 : ℕ) := by
    exact_mod_cast this
  have p : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  rw [Nat.add_sub_cancel, ← mul_div_assoc, div_eq_iff p.ne', ← h]
  ring

lemma choose_split_zero (M t : ℕ) (ht : t ≤ M) :
    ((M + 1).choose t : ℝ) * (1 - t / (M + 1 : ℕ)) = M.choose t := by
  have p : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have := Nat.choose_mul_succ_eq M t
  have h : (M.choose t : ℝ) * (M + 1 : ℕ) = (M + 1).choose t * ((M + 1 : ℕ) - t) := by
    rw [← Nat.cast_sub (by omega)]
    exact_mod_cast this
  field_simp
  linarith

theorem count_lower {n a : ℕ} (ha : 0 < a) (han : a < n) (M : ℕ) (t : Fin n → ℕ)
    (ht : ∀ j, t j ≤ M) (hs : ∑ j, t j = a * M) :
    central n a ^ M * ∏ j, ((M.choose (t j) : ℕ) : ℝ) ≤ count M a t := by
  induction M generalizing t with
  | zero =>
    have h0 : ∀ j, t j = 0 := fun j => Nat.le_zero.1 (ht j)
    simp [count, HasSums, h0]
  | succ M ih =>
    have hM : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have hc : 0 ≤ central n a := by unfold central; positivity
    have row := central_le ha han (v := fun j => (t j : ℝ) / (M + 1 : ℕ))
      (fun j => by positivity)
      (fun j => (div_le_one hM).2 (by exact_mod_cast ht j))
      (by rw [← sum_div, ← Nat.cast_sum, hs]; push_cast; field_simp)
    rw [gen_coeff] at row
    rw [count_succ]
    calc central n a ^ (M + 1) * ∏ j, (((M + 1).choose (t j) : ℕ) : ℝ)
        = central n a ^ M * (∏ j, (((M + 1).choose (t j) : ℕ) : ℝ)) * central n a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left row (by positivity)
      _ = ∑ x : Fin n → Bool, if ∑ j, (x j).toNat = a then central n a ^ M *
            ∏ j, ((((M + 1).choose (t j) : ℕ) : ℝ) *
              if x j then (t j : ℝ) / (M + 1 : ℕ) else 1 - (t j : ℝ) / (M + 1 : ℕ)) else 0 := by
          rw [mul_sum]
          apply sum_congr rfl
          intro x _
          split_ifs
          · rw [prod_mul_distrib]; ring
          · ring
      _ ≤ _ := by
          apply sum_le_sum
          intro x _
          split_ifs with hx
          swap
          · exact le_rfl
          by_cases hv : ∀ j, (x j).toNat ≤ t j ∧ t j - (x j).toNat ≤ M
          · have E : ∏ j, ((((M + 1).choose (t j) : ℕ) : ℝ) *
                if x j then (t j : ℝ) / (M + 1 : ℕ) else 1 - (t j : ℝ) / (M + 1 : ℕ)) =
                ∏ j, ((M.choose (t j - (x j).toNat) : ℕ) : ℝ) := by
              apply prod_congr rfl
              intro j _
              have := hv j
              cases hxj : x j
              · simp only [hxj, Bool.toNat_false, Nat.sub_zero] at this
                simpa using choose_split_zero M (t j) this.2
              · simp only [hxj, Bool.toNat_true] at this
                simpa using choose_split_one M (t j) this.1
            rw [E]
            refine (ih (fun j => t j - (x j).toNat) (fun j => (hv j).2) ?_).trans ?_
            · have : ∑ j, (t j - (x j).toNat) + ∑ j, (x j).toNat = ∑ j, t j := by
                rw [← sum_add_distrib]
                exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hv j).1
              rw [hx, hs] at this
              have e : a * (M + 1) = a * M + a := by ring
              omega
            · apply le_of_eq
              unfold count HasSums
              apply sum_congr rfl
              intro Y _
              congr 1
              apply propext
              constructor
              · rintro ⟨p, q⟩
                exact ⟨p, fun j => by have := q j; have := (hv j).1; dsimp only at *; omega⟩
              · rintro ⟨p, q⟩
                exact ⟨p, fun j => by have := q j; dsimp only at *; omega⟩
          · push Not at hv
            obtain ⟨j, hj⟩ := hv
            have z : ∏ j, ((((M + 1).choose (t j) : ℕ) : ℝ) *
                if x j then (t j : ℝ) / (M + 1 : ℕ) else 1 - (t j : ℝ) / (M + 1 : ℕ)) = 0 := by
              apply prod_eq_zero (mem_univ j)
              have h1 := ht j
              cases hxj : x j
              · simp only [hxj, Bool.toNat_false, Nat.sub_zero, zero_le, forall_true_left] at hj
                have : t j = M + 1 := by omega
                simp only [this, Bool.false_eq_true, ite_false, div_self hM.ne', sub_self, mul_zero]
              · simp only [hxj, Bool.toNat_true] at hj
                have : t j = 0 := by omega
                simp [this]
            rw [z, mul_zero]
            exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

end MarginCost
