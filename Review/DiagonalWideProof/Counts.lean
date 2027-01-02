module

public import Review.DiagonalWideProof.Limit

@[expose] public section

/-! # Sequences with given numbers of the letters, and means over sequences as lattice sums -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset
open scoped Classical Nat

variable {B : Type} [Fintype B]

/-- The number of times a letter occurs. -/
def cnt {n : ℕ} (c : Fin n → B) (x : B) : ℕ := #{j | c j = x}

theorem cnt_sum {n : ℕ} (c : Fin n → B) : ∑ x, cnt c x = n := by
  have := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_fin] at this
  exact this.symm

theorem cnt_cons {n : ℕ} (b : B) (c : Fin n → B) (x : B) : cnt (Fin.cons b c : Fin (n + 1) → B) x = (if b = x then 1 else 0) + cnt c x := by
  unfold cnt
  simp only [card_filter]
  rw [Fin.sum_univ_succ]; simp

/-- The multinomial count. -/
theorem fiber : ∀ (n : ℕ) (κ : B → ℕ), ∑ x, κ x = n → #{c : Fin n → B | ∀ x, cnt c x = κ x} * ∏ x, (κ x)! = n ! := by
  intro n
  induction n with
  | zero =>
    intro κ h
    have z : ∀ x, κ x = 0 := fun x => (sum_eq_zero_iff.mp h) x (mem_univ x)
    have e : (univ.filter fun c : Fin 0 → B => ∀ x, cnt c x = κ x) = univ := by
      ext c; simp [cnt, z]
    rw [e]; simp [z]
  | succ n ih =>
    intro κ h
    have s1 : #{c : Fin (n + 1) → B | ∀ x, cnt c x = κ x} = ∑ b : B, #{c : Fin n → B | ∀ x, (if b = x then 1 else 0) + cnt c x = κ x} := by
      simp only [card_filter]
      rw [← (Fin.consEquiv fun _ => B).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      refine if_congr (forall_congr' fun x => ?_) rfl rfl
      change cnt (Fin.cons b c : Fin (n + 1) → B) x = _ ↔ _
      rw [cnt_cons]
    have s2 : ∀ b : B, #{c : Fin n → B | ∀ x, (if b = x then 1 else 0) + cnt c x = κ x} * ∏ x, (κ x)! = κ b * n ! := by
      intro b
      rcases Nat.eq_zero_or_pos (κ b) with q | q
      · have : (univ.filter fun c : Fin n → B => ∀ x, (if b = x then 1 else 0) + cnt c x = κ x) = ∅ := by
          rw [filter_eq_empty_iff]; intro c _ hc
          have := hc b; rw [if_pos rfl, q] at this; omega
        rw [this, q]; simp
      · set κ' : B → ℕ := Function.update κ b (κ b - 1) with hκ
        have e : ∀ x, (if b = x then 1 else 0) + κ' x = κ x := by
          intro x; by_cases hx : b = x
          · subst hx; rw [if_pos rfl, hκ, Function.update_self]; omega
          · rw [if_neg hx, hκ, Function.update_of_ne (Ne.symm hx), zero_add]
        have t : ∑ x, κ' x = n := by
          have := sum_congr rfl fun x (_ : x ∈ (univ : Finset B)) => e x
          rw [sum_add_distrib, h] at this; simp at this; omega
        have f : (univ.filter fun c : Fin n → B => ∀ x, (if b = x then 1 else 0) + cnt c x = κ x) = univ.filter fun c => ∀ x, cnt c x = κ' x := by
          ext c; simp only [mem_filter, mem_univ, true_and]
          exact forall_congr' fun x => by rw [← e x]; omega
        have p : ∏ x, (κ x)! = κ b * ∏ x, (κ' x)! := by
          rw [← mul_prod_erase univ _ (mem_univ b), ← mul_prod_erase univ (fun x => (κ' x)!) (mem_univ b), ← mul_assoc]
          congr 1
          · rw [hκ, Function.update_self]; exact (Nat.mul_factorial_pred (by omega)).symm
          · exact prod_congr rfl fun x hx => by rw [hκ, Function.update_of_ne (ne_of_mem_erase hx)]
        rw [f, p, mul_left_comm, ih κ' t]
    rw [s1, sum_mul, sum_congr rfl fun b _ => s2 b, ← sum_mul, h, Nat.factorial_succ]

/-- The weight of a count vector with sum zero is the number of sequences, up to a common factor. -/
theorem count_wt {k : ℕ} (hk : 1 ≤ k) (h : B → ℤ) (h0 : ∑ x, h x = 0) :
    (#{c : Fin (Fintype.card B * k) → B | ∀ x, (cnt c x : ℤ) = k + h x} : ℝ) * (k ! : ℝ) ^ Fintype.card B = (Fintype.card B * k)! * ∏ x, wt1 k (h x) := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  by_cases q : ∀ x, 0 ≤ (k : ℤ) + h x
  · set κ : B → ℕ := fun x => ((k : ℤ) + h x).toNat with hκ
    have e : ∀ x, (κ x : ℤ) = k + h x := fun x => Int.toNat_of_nonneg (q x)
    have t : ∑ x, κ x = Fintype.card B * k := by
      have : ((∑ x, κ x : ℕ) : ℤ) = Fintype.card B * k := by
        push_cast; rw [sum_congr rfl fun x _ => e x, sum_add_distrib, h0]; simp
      exact_mod_cast this
    have f := fiber _ κ t
    have fe : (univ.filter fun c : Fin (Fintype.card B * k) → B => ∀ x, (cnt c x : ℤ) = k + h x) = univ.filter fun c => ∀ x, cnt c x = κ x := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      exact forall_congr' fun x => by rw [← e x]; exact Nat.cast_inj
    have p0 : (∏ x, ((κ x)! : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun x _ => by positivity
    have w : ∏ x, wt1 k (h x) = (k ! : ℝ) ^ Fintype.card B / ∏ x, ((κ x)! : ℝ) := by
      have : ∀ x, wt1 k (h x) = (k ! : ℝ) * (k : ℝ) ^ h x / (κ x)! := fun x => by rw [wt1, if_pos (q x)]
      simp only [this]
      rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ]
      have z : ∏ x, (k : ℝ) ^ h x = 1 := by
        have g : ∀ S : Finset B, ∏ x ∈ S, (k : ℝ) ^ h x = (k : ℝ) ^ ∑ x ∈ S, h x := fun S => by
          induction S using Finset.induction_on with
          | empty => simp
          | insert x S hx ih => rw [prod_insert hx, sum_insert hx, ih, zpow_add₀ k0]
        rw [g, h0, zpow_zero]
      rw [z, mul_one]
    have f' : (#{c : Fin (Fintype.card B * k) → B | ∀ x, cnt c x = κ x} : ℝ) * ∏ x, ((κ x)! : ℝ) = (Fintype.card B * k)! := by exact_mod_cast f
    rw [fe, w, ← f']; field_simp
  · push Not at q
    obtain ⟨x, hx⟩ := q
    have e1 : (univ.filter fun c : Fin (Fintype.card B * k) → B => ∀ x, (cnt c x : ℤ) = k + h x) = ∅ := by
      rw [filter_eq_empty_iff]; intro c _ hc
      have := hc x; omega
    have e2 : ∏ x, wt1 k (h x) = 0 := prod_eq_zero (mem_univ x) (by rw [wt1, if_neg (by omega)])
    rw [e1, e2]; simp

end DiagonalWide
