module

public import Review.ExpansionProof.ConverseMass

@[expose] public section

/-!
# Choosing the repeated row and column of a ternary square

For a square of side u, multiply the extra weight over all u² choices.
Each old entry contributes once for every new position. Comparison with
the maximum yields one favorable choice including its corner.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Finset
open scoped Classical

variable {u : ℕ} {r p q d : ℝ}

/-- Only the probability factors from the newly filled positions. -/
def extra (r p q : ℝ) (a b : ℕ) (x : Sample u u) (i j : Fin u) :=
  colMass r p q (transpose x i)^a * colMass r p q (x j)^b *
    ![r, p, q] (x j i)^(a*b)

theorem extra_nonneg (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (a b : ℕ) (x : Sample u u) (i j : Fin u) : 0 ≤ extra r p q a b x i j :=
  mul_nonneg (mul_nonneg (pow_nonneg (colMass_nonneg hr hp hq _) _)
    (pow_nonneg (colMass_nonneg hr hp hq _) _))
    (pow_nonneg (entryMass_nonneg hr hp hq _) _)

theorem extra_product (a b : ℕ) (x : Sample u u) :
    (∏ i, ∏ j, extra r p q a b x i j) = weight r p q x ^ (u*a + u*b + a*b) := by
  simp only [extra, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
  change (weight r p q (transpose x) ^ a)^u * (weight r p q x ^ b)^u *
    weight r p q (transpose x)^(a*b) = _
  rw [weight_transpose, ← pow_mul, ← pow_mul, Nat.mul_comm a u, Nat.mul_comm b u,
    ← pow_add, ← pow_add]

theorem exists_favorable (hu : 0 < u) (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (a b : ℕ) (x : Sample u u) (hx : d^(u*u) ≤ weight r p q x) :
    ∃ i j, d^(u*a + u*b + a*b) * weight r p q x ≤
      weight r p q (duplicate a b i j x) := by
  let f := extra r p q a b x
  have hs : (univ : Finset (Fin u × Fin u)).Nonempty :=
    ⟨(⟨0, hu⟩, ⟨0, hu⟩), mem_univ _⟩
  obtain ⟨⟨i,j⟩, _, hmax⟩ := exists_max_image univ (fun z => f z.1 z.2) hs
  have hle (k l : Fin u) : f k l ≤ f i j := hmax (k,l) (mem_univ _)
  have h₀ (k l : Fin u) : 0 ≤ f k l := extra_nonneg hr hp hq a b x k l
  refine ⟨i, j, ?_⟩
  rw [weight_duplicate]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg hr hp hq _)
  apply (pow_le_pow_iff_left₀ (by positivity) (h₀ i j) (Nat.mul_pos hu hu).ne').mp
  calc
    _ = (d^(u*u))^(u*a + u*b + a*b) := by rw [← pow_mul, Nat.mul_comm _ (u*u), pow_mul]
    _ ≤ weight r p q x^(u*a + u*b + a*b) := pow_le_pow_left₀ (by positivity) hx _
    _ = ∏ k, ∏ l, f k l := (extra_product _ _ _).symm
    _ ≤ ∏ _k : Fin u, ∏ _l : Fin u, f i j := by
      exact prod_le_prod₀ (fun k _ => prod_nonneg (fun l _ => h₀ k l))
        (fun k _ => prod_le_prod₀ (fun l _ => h₀ k l) (fun l _ => hle k l))
    _ = (f i j)^(u*u) := by simp only [prod_const, card_univ, Fintype.card_fin, pow_mul]

/-- Make the choice on all samples, with the claimed cost on the good set. -/
theorem adaptive_choice (hu : 0 < u) (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (a b : ℕ) :
    ∃ i j : Sample u u → Fin u, ∀ x, d^(u*u) ≤ weight r p q x →
      d^(u*a + u*b + a*b) * weight r p q x ≤ weight r p q (duplicate a b (i x) (j x) x) := by
  have h (x : Sample u u) : ∃ i j : Fin u, d^(u*u) ≤ weight r p q x →
      d^(u*a + u*b + a*b) * weight r p q x ≤ weight r p q (duplicate a b i j x) := by
    by_cases hx : d^(u*u) ≤ weight r p q x
    · obtain ⟨i, j, hij⟩ := exists_favorable hu hr hp hq hd a b x hx
      exact ⟨i, j, fun _ => hij⟩
    · exact ⟨⟨0, hu⟩, ⟨0, hu⟩, fun h => (hx h).elim⟩
  choose i j hle using h
  exact ⟨i, j, hle⟩

end FiniteMath.Boundary.Converse
end
