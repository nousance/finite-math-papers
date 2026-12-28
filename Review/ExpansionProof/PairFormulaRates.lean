module

public import Review.ExpansionProof.PairFormulaBounds
public import Review.ExpansionProof.LocalProbRates

@[expose] public section

/-! # Uniform constants for the signed-pair estimates -/

noncomputable section
namespace FiniteMath.Boundary.Pairs

open Filter

theorem eventually_small (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → (n : ℝ)*δ^2 ≤ T → Small ρ δ := by
  filter_upwards [LocalProb.eventually_entry_bound T (q := 3/5) (by norm_num)]
    with n hn ρ δ hρ h₀ hd
  obtain ⟨hp, hb, hq⟩ := hn ρ δ hρ (by linarith) hd
  exact ⟨hρ, hp, hb, h₀, hq⟩

theorem rect_rates :
    ∀ᶠ n : ℕ in atTop, loss n ≤ (2/5 : ℝ)^n ∧ 5 * budget n ≤ (3/4 : ℝ)^n := by
  filter_upwards [eventually_ge_atTop 1,
    Square.eventually_poly_mul_pow (a := 9/25) (b := 2/5) (by norm_num) (by norm_num) 144 4,
    Square.eventually_poly_mul_pow (a := 3/5) (b := 3/4) (by norm_num) (by norm_num) 20 2]
    with n hn h₁ h₂
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ)+1 ≤ 2*n := by linarith
  constructor
  · calc
      loss n ≤ 9 * (2 * (n : ℝ))^4 * (9/25 : ℝ)^n := by unfold loss; gcongr
      _ = 144 * (n : ℝ)^4 * (9/25 : ℝ)^n := by ring
      _ ≤ _ := h₁.le
  · calc
      5 * budget n ≤ 5 * ((2 * (n : ℝ))^2 * (3/5 : ℝ)^n) := by unfold budget; gcongr
      _ = 20 * (n : ℝ)^2 * (3/5 : ℝ)^n := by ring
      _ ≤ _ := h₂.le

/-- The shift from n retained columns to size n+1 multiplies the coefficient
of the two losses by 25/9. All three error terms fit under a quartic factor. -/
theorem square_rate {b : ℝ} (hb : 0 < b) (hb' : b < 1/2) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop, error n (b^(n+1)) ≤ c^(n+1) := by
  let a := max b (9/25)
  have hba : b ≤ a := le_max_left _ _
  have h₉ : 9/25 ≤ a := le_max_right _ _
  have ha := hb.trans_le hba
  obtain ⟨c, hac, hc⟩ := exists_between (show a < 1/2 from max_lt hb' (by norm_num))
  refine ⟨c, ha.trans hac, hc, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (Square.eventually_poly_mul_pow ha.le hac 53 4)] with n hn
  simp only [Nat.cast_add, Nat.cast_one] at hn
  have h₁ : 1 ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₄ : (n : ℝ)+1 ≤ ((n : ℝ)+1)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : 1 ≤ (4:ℕ))
  have hb₁ : b^(n+1) ≤ ((n : ℝ)+1)^4 * a^(n+1) :=
    (pow_le_pow_left₀ hb.le hba _).trans
      (le_mul_of_one_le_left (pow_nonneg ha.le _) (h₁.trans h₄))
  have hq : (1/4 : ℝ) ≤ a := by linarith
  calc
    error n (b^(n+1)) =
        50 * ((n : ℝ)+1)^4 * (9/25 : ℝ)^(n+1) +
          (b^(n+1) + 2 * ((n : ℝ)+1) * (1/4 : ℝ)^(n+1)) := by
      unfold error loss
      rw [pow_succ (9/25 : ℝ)]
      ring
    _ ≤ 50 * ((n : ℝ)+1)^4 * a^(n+1) +
          (((n : ℝ)+1)^4 * a^(n+1) + 2 * ((n : ℝ)+1)^4 * a^(n+1)) := by
      refine add_le_add ?_ (add_le_add hb₁ ?_) <;> gcongr
    _ = 53 * ((n : ℝ)+1)^4 * a^(n+1) := by ring
    _ ≤ _ := hn.le

theorem uniform_square (gap : SquareGap) (T : ℝ) (hT : 0 ≤ T) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank < n) - 2 * main ρ δ n n| ≤ c^n ∧
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank = n-1) - 2 * main ρ δ n n| ≤ c^n ∧
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank ≤ n-2) ≤ c^n := by
  obtain ⟨w, b, hw, hb, hb', hg⟩ := gap T hT
  obtain ⟨c, hc, hc', hr⟩ := square_rate hb hb'
  refine ⟨min w (1/4), c, lt_min hw (by norm_num), hc, hc', ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and (hr.and (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (N+1), hg, eventually_small T]
    with n hn hgn hs ρ δ hρ hρ' hd
  obtain ⟨hρw, hρ4⟩ := le_min_iff.mp hρ'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨hgk, hrk, hk⟩ := hN k (by omega)
  have hdk : (k : ℝ) * δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (sq_nonneg δ)).trans hd
  have hek : exception ρ δ k ≤ (3/5)^k :=
    (hgk ρ δ hρ hρw hdk).trans (pow_le_pow_left₀ hb.le (by linarith) k)
  exact square_bounds (hs ρ δ hρ hρ4 hd) hk hek (hgn ρ δ hρ hρw hd) hrk

end FiniteMath.Boundary.Pairs
end
