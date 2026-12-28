module

public import Review.MarginSystemProof.OneSystem

@[expose] public section

/-! # Removing a few rows from the normalizing factor -/

noncomputable section
namespace MarginSystem
open MarginGood Finset MarginCost
open scoped Real Classical

/-- The estimate for the quotient of the factors B(M) and B(M + s). -/
theorem norma_shift {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {M s n : ℕ} (hM : 0 < M) (hn : 2 ≤ n) :
    norma p M n ≤ Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s * norma p (M + s) n := by
  have q0 : 0 < 1 - p := sub_pos.2 p1
  have Mr : (0 : ℝ) < M := by exact_mod_cast hM
  have nr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have v0 : 0 < 2 * π * (p * (1 - p)) := by have := Real.pi_pos; positivity
  have wpos : ∀ N : ℕ, 0 < N → 0 < width p N := by
    intro N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    unfold width; exact Real.sqrt_pos.2 (by positivity)
  have wM := wpos M hM
  have wm := wpos (M + s) (by omega)
  have wn := wpos n (by omega)
  have up : width p n ≤ n := by
    unfold width
    rw [Real.sqrt_le_left (by positivity)]
    have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have : 2 * π * (p * (1 - p)) ≤ 2 * 4 * (1 / 4) := by
      have := Real.pi_le_four; have := Real.pi_pos; gcongr
    nlinarith
  have ratio : width p (M + s) ≤ Real.exp (s / M : ℝ) * width p M := by
    unfold width
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have e : ((M + s : ℕ) : ℝ) = (1 + s / M) * M := by push_cast; field_simp
    have h1 : (1 + s / M : ℝ) ≤ Real.exp (s / M : ℝ) ^ 2 := by
      have a := Real.add_one_le_exp (s / M : ℝ)
      have b : (1 : ℝ) ≤ Real.exp (s / M : ℝ) := Real.one_le_exp (by positivity)
      nlinarith
    rw [e]
    calc _ = (1 + s / M : ℝ) * (2 * π * (p * (1 - p)) * M) := by ring
      _ ≤ _ := by gcongr
  have a1 : (width p M)⁻¹ ≤ Real.exp (s / M : ℝ) * (width p (M + s))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ wm, inv_mul_eq_div, div_le_iff₀ wM]; exact ratio
  have a2 : (width p n)⁻¹ ^ M ≤ (n : ℝ) ^ s * (width p n)⁻¹ ^ (M + s) := by
    have : (width p n)⁻¹ ^ M = (width p n) ^ s * (width p n)⁻¹ ^ (M + s) := by
      rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ wn.ne', one_pow, mul_one]
    rw [this]
    gcongr
  unfold norma
  calc _ ≤ (Real.exp (s / M : ℝ) * (width p (M + s))⁻¹) ^ n * ((n : ℝ) ^ s * (width p n)⁻¹ ^ (M + s)) := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; ring

/-- The number of column sums left by k₁ determined rows. -/
lemma few_lists (n k₁ c : ℕ) : #(Fintype.piFinset fun _ : Fin n => Finset.Icc (c - k₁) c) ≤ (k₁ + 1) ^ n := by
  rw [Fintype.card_piFinset]
  calc _ ≤ ∏ _j : Fin n, (k₁ + 1) := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => by
        rw [Nat.card_Icc]; omega
    _ = _ := by simp

end MarginSystem
