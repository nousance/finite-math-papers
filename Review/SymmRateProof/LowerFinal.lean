module

public import Review.SymmRateProof.Cases

@[expose] public section

/-! # Upper bounds for the exponent -/

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmBias FiniteMath.SymmCount
open scoped Classical

theorem min_err {L A B x n Z h K1 K2 : ℝ} (L0 : 0 ≤ L) (K10 : 0 ≤ K1) (K20 : 0 ≤ K2)
    (n0 : 0 ≤ n) (Z0 : 0 ≤ Z) (h0 : 0 ≤ h) (M : ℝ)
    (h1 : x ≤ L*(M-A) + K1*(n*(Z+1+h))) (h2 : x ≤ L*(M-B) + K2*(n*(Z+1+h))) :
    x ≤ L*(M - max A B) + (K1+K2)*(n*(Z+1+h)) := by
  have w : 0 ≤ n*(Z+1+h) := by positivity
  have w1 := mul_nonneg K10 w
  have w2 := mul_nonneg K20 w
  rcases le_total A B with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- Rank `t` when zero is at least as likely as one or the diagonal is free. -/
theorem rate_upper {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (hol : Bool) (n t : ℕ), 2 ≤ t → t ≤ n → (p ≤ 1/2 ∨ hol = false) →
      0 < rankProb p hol n t ∧ -Real.logb 2 (rankProb p hol n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*n := by
  obtain ⟨K1, K10, H1⟩ := seeds_bound hp hp1
  obtain ⟨K2, K20, H2⟩ := hubs_bound hp hp1
  have L0 : 0 ≤ Real.logb 2 (1/max p (1-p)) := Real.logb_nonneg (by norm_num)
    ((one_le_div (lt_max_of_lt_left hp)).2 (max_lt hp1 (by linarith)).le)
  refine ⟨(K1+K2)*7, by positivity, fun hol n t ht hn hc => ?_⟩
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have n1 : 1 ≤ n := by omega
  -- weaken the parameters `Z`, `h` to 3
  have weak : ∀ {K Z h x y : ℝ}, 0 ≤ K → Z ≤ 3 → h ≤ 3 → x ≤ y + K*(n*(Z+1+h)) →
      x ≤ y + K*(n*(3+1+3)) := by
    intro K Z h x y hK hZ hh hx
    refine hx.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) n0) hK) _)
  have fin : ∀ {P : ℝ}, (0 < P ∧ -Real.logb 2 P ≤
      Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - (t:ℝ)^2/2) + K1*(n*(3+1+3))) →
      -Real.logb 2 P ≤ Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - ((n:ℝ)*t/2 - (t:ℝ)^2/8)) +
        K2*(n*(3+1+3)) → 0 < P ∧ -Real.logb 2 P ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + (K1+K2)*7*n := by
    intro P h1 h2
    refine ⟨h1.1, (min_err L0 K10 K20 n0 (by norm_num) (by norm_num) _ h1.2 h2).trans (le_of_eq ?_)⟩
    unfold lead; ring
  by_cases hs : p ≤ 1/2
  · have h1 := H1 hol n t 0 0 le_rfl n1 (Nat.zero_le _) hn (sparse_first hs hol ht)
    refine fin ⟨h1.1, weak K10 (by norm_num) (by norm_num) h1.2⟩ ?_
    rcases Nat.even_or_odd' t with ⟨a, rfl | rfl⟩
    · exact weak K20 (by norm_num) (by norm_num)
        (H2 hol n _ a 0 0 le_rfl n1 rfl hn (sparse_even_hubs hs hol hn)).2
    · obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
      have e : 2*(b+1)+1 = 2*b+3 := by ring
      rw [e] at hn ⊢
      exact weak K20 (by norm_num) (by norm_num)
        (H2 hol n _ b 3 3 (by norm_num) n1 rfl hn (sparse_odd_hubs hs hol hn)).2
  · obtain rfl : hol = false := hc.resolve_left hs
    have hs' : 1/2 < p := not_le.1 hs
    have h1 := H1 false n t 1 0 le_rfl n1 (by omega) hn (dense_free_first hs' ht hn)
    refine fin ⟨h1.1, weak K10 (by norm_num) (by norm_num) h1.2⟩ ?_
    rcases Nat.even_or_odd' t with ⟨a, rfl | rfl⟩
    · obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
      have e : 2*(b+1) = 2*b+2 := by ring
      rw [e] at hn ⊢
      exact weak K20 (by norm_num) (by norm_num)
        (H2 false n _ b 2 0 le_rfl n1 rfl hn (dense_free_even_hubs hs' hn)).2
    · exact weak K20 (by norm_num) (by norm_num)
        (H2 false n _ a 1 0 le_rfl n1 rfl hn (dense_free_odd_hubs hs' hn)).2

/-- A number of classes near `√t` of the parity of `t`. -/
theorem classes (t : ℕ) (ht : 2 ≤ t) : ∃ a k : ℕ, 2 ≤ k ∧ 2*a+k = t ∧ √(t:ℝ) ≤ k ∧ (k:ℝ) ≤ √t + 2 := by
  have h1 := Nat.sqrt_le' t
  have h2 := Nat.lt_succ_sqrt' t
  have up : √(t:ℝ) ≤ Nat.sqrt t + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast h2.le
  have lo : (Nat.sqrt t : ℝ) ≤ √t := Real.le_sqrt_of_sq_le (by exact_mod_cast h1)
  have s1 : 1 ≤ Nat.sqrt t := Nat.sqrt_pos.2 (by omega)
  have small : Nat.sqrt t + 1 ≤ t := by
    by_contra h
    have : t ≤ Nat.sqrt t := by omega
    nlinarith
  rcases Nat.even_or_odd' (t - (Nat.sqrt t + 1)) with ⟨a, e | e⟩
  · refine ⟨a, Nat.sqrt t + 1, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith
  · refine ⟨a, Nat.sqrt t + 2, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Rank `t` in the dense hollow case. -/
theorem rate_upper_dense {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (n t : ℕ), 2 ≤ t → t ≤ n →
      0 < rankProb p true n t ∧ -Real.logb 2 (rankProb p true n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*(n*√t + (n:ℝ)^2/√t) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K1, K10, H1⟩ := seeds_bound hp0 hp1
  obtain ⟨K2, K20, H2⟩ := hubs_bound hp0 hp1
  have L0 : 0 ≤ Real.logb 2 (1/max p (1-p)) := Real.logb_nonneg (by norm_num)
    ((one_le_div (lt_max_of_lt_left hp0)).2 (max_lt hp1 (by linarith)).le)
  refine ⟨(K1+K2)*4, by positivity, fun n t ht hn => ?_⟩
  obtain ⟨a, k, hk, e, k1, k2⟩ := classes t ht
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have s1 : (1:ℝ) ≤ √t := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ t))
  have Z0 : 0 ≤ (n:ℝ)/k := by positivity
  have h1 := H1 true n t k _ Z0 (by omega) (by omega) hn (dense_hollow_first hp hk (by omega) hn)
  have h2 := H2 true n t a k _ Z0 (by omega) e hn (e ▸ dense_hollow_hubs hp hk (by omega))
  refine ⟨h1.1, (min_err L0 K10 K20 n0 Z0 (Nat.cast_nonneg k) _ h1.2 h2.2).trans ?_⟩
  unfold lead
  refine add_le_add_right ?_ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg K10 K20)
  have g1 : (n:ℝ)*(n/k) ≤ (n:ℝ)^2/√t := by
    rw [← mul_div_assoc, ← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) k1
  have g2 : (n:ℝ)*(1+k) ≤ n*(4*√t) := mul_le_mul_of_nonneg_left (by linarith) n0
  have g3 : 0 ≤ (n:ℝ)^2/√t := by positivity
  nlinarith

end FiniteMath.SymmRate
