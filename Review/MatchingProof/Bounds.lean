module

public import Review.MatchingProof.Bregman
public import Review.MatchingProof.Capacity

@[expose] public section

/-! # The two bounds for regular bipartite graphs -/

noncomputable section
namespace Matching
open Finset
open scoped Nat Classical

theorem lower {n d : ℕ} (hd : 1 ≤ d) (G : Fin n → Fin n → Bool) (r : ∀ i, #{j | G i j = true} = d)
    (c : ∀ j, #{i | G i j = true} = d) :
    (n ! : ℝ) * ((d : ℝ) / n) ^ n ≤ #{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have s : ∀ x : Fin n → Bool, #{j | x j = true} = d → ∑ j, (if x j = true then (1 : ℝ) / d else 0) = 1 := by
    intro x hx
    rw [← sum_filter, sum_const, hx, nsmul_eq_mul, mul_one_div_cancel d0.ne']
  have h := falikman (a := fun i j => if G i j = true then (1 : ℝ) / d else 0)
    (fun i j => by split_ifs <;> positivity) (fun i => s _ (r i)) fun j => s (fun i => G i j) (c j)
  rw [Fintype.card_fin] at h
  have e : ∑ τ : Equiv.Perm (Fin n), ∏ i, (if G i (τ i) = true then (1 : ℝ) / d else 0) =
      #{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} * (1 / d) ^ n := by
    rw [card_filter, Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro τ _
    by_cases k : ∀ i, G i (τ i) = true
    · rw [prod_congr rfl fun i _ => ite_eq_left (k i), prod_const, card_univ, Fintype.card_fin, ite_eq_left k]; simp
    · rw [ite_eq_right k]
      push Not at k
      obtain ⟨i, hi⟩ := k
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]; simp
  rw [e] at h
  calc (n ! : ℝ) * ((d : ℝ) / n) ^ n = (n ! : ℝ) / n ^ n * d ^ n := by rw [div_pow]; ring
    _ ≤ #{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} * (1 / d) ^ n * d ^ n := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow, one_div_mul_cancel d0.ne', one_pow, mul_one]

/-- Both bounds. -/
theorem bounds (n d : ℕ) (hd : 1 ≤ d) (G : Fin n → Fin n → Bool) (r : ∀ i, #{j | G i j = true} = d)
    (c : ∀ j, #{i | G i j = true} = d) :
    (n ! : ℝ) * ((d : ℝ) / n) ^ n ≤ #{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} ∧
    (#{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} : ℝ) ≤ (d ! : ℝ) ^ ((n : ℝ) / d) :=
  ⟨lower hd G r c, bregman hd G r⟩

end Matching
