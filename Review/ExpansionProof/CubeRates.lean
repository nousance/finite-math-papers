module

public import Review.ExpansionProof.CubeError
public import Review.ExpansionProof.LocalProbRates

@[expose] public section

/-! # Uniform rates for the two cube-section estimates -/

noncomputable section
namespace FiniteMath.Boundary.Cube

open Filter

variable {m : ℕ} {a d ρ δ A : ℝ}

/-- Shrinking the density window makes every prescribed sign cost at least a,
uniformly over the admissible bias. -/
theorem sign_lower (T : ℝ) (ha : 0 < a) (ha' : a < 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ (1/2-a)/2 → (m : ℝ) * δ^2 ≤ T →
      a ≤ pos ρ δ ∧ a ≤ neg ρ δ := by
  let q := 1/2 + (1/2-a)/2
  have hq : 1/2 < q := by unfold q; linarith
  filter_upwards [LocalProb.eventually_entry_bound T hq] with m hm ρ δ hρ hr ht
  have h := (hm ρ δ hρ (by linarith) ht).2.2
  have hp : pos ρ δ ≤ q := h 1
  have hn : neg ρ δ ≤ q := h 2
  unfold q at hp hn
  constructor <;> linarith [pos_neg_sum ρ δ]

/-- Each of the two square events costs at most d^(m+1), each rectangular
exception at most (3/4)^m, and the error in the pair formula at most d^m. -/
def error (d a : ℝ) (m : ℕ) : ℝ :=
  2 * (d/a)^(m+1) + (2 * (m : ℝ) + 1) * ((3/4 : ℝ)^m + (3/4 : ℝ)^m) + 2^m * d^m

theorem error_rate (hd : 0 < d) (hda : d < a) (ha : a < 1/2) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ m : ℕ in atTop, error d a m ≤ c^m := by
  let b := max (d/a) (3/4)
  have ha₀ := hd.trans hda
  have hq := div_pos hd ha₀
  have hq' := (div_lt_one ha₀).mpr hda
  have hb₁ : d/a ≤ b := le_max_left _ _
  have hb₂ : 3/4 ≤ b := le_max_right _ _
  have hb₃ : 2*d ≤ b := by
    refine le_trans ?_ hb₁
    rw [le_div_iff₀ ha₀]
    nlinarith
  have hb := hq.trans_le hb₁
  have hb' : b < 1 := max_lt hq' (by norm_num)
  obtain ⟨c, hbc, hc⟩ := exists_between hb'
  refine ⟨c, hb.trans hbc, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Square.eventually_poly_mul_pow hb.le hbc 9 1]
    with m hm h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (d/a)^(m+1) ≤ b^m :=
    (pow_le_pow_of_le_one hq.le hq'.le (Nat.le_succ m)).trans
      (pow_le_pow_left₀ hq.le hb₁ m)
  have h₂ := pow_le_pow_left₀ (by norm_num) hb₂ m
  have h₃ := pow_le_pow_left₀ (by positivity) hb₃ m
  unfold error
  rw [← mul_pow]
  calc
    _ ≤ 2 * b^m + (2 * (m : ℝ) + 1) * (b^m + b^m) + b^m := by gcongr
    _ ≤ 9 * (m : ℝ)^1 * b^m := by
      linarith [le_mul_of_one_le_left (pow_nonneg hb.le m) hm']
    _ ≤ _ := h.le

theorem transfer (hd : 0 < d) (ha : 0 < a)
    (hρ : 0 ≤ ρ) (hp : a ≤ pos ρ δ) (hn : a ≤ neg ρ δ)
    (hs : prob ρ (pos ρ δ) (neg ρ δ)
      (fun x : Sample (m+1) (m+1) => ¬ full (mat x) ∧ pairFree x) ≤ d^(m+1))
    (ht : prob ρ (pos ρ δ) (neg ρ δ)
      (fun x : Sample (m+1) (m+1) => ((mat x).map (Int.castRingHom ℝ)).rank ≤ m+1-2)
        ≤ d^(m+1))
    (hr : |prob ρ (pos ρ δ) (neg ρ δ) (pairEvent (m := m)) - A| ≤ d^m)
    (hf : prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => ¬ full (mat x)) ≤ (3/4)^m)
    (hc : prob ρ (pos ρ δ) (neg ρ δ) (hasColPair (m := m) (l := m+1)) ≤ (3/4)^m) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => cubeS x ≠ cubeX x) ≤ error d a m ∧
    |cubeMean ρ δ m - (2 * (m : ℝ) * (1-ρ)^(m+1) + 2^m * A)| ≤ error d a m := by
  have hp₀ := ha.le.trans hp
  have hn₀ := ha.le.trans hn
  have hb : chargeMean ρ δ m ≤ 2 * (d/a)^(m+1) := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _), two_mul]
    exact (charge_bound hρ ha.le hp hn m).trans
      ((prob_or_le hρ hp₀ hn₀ _ _).trans (add_le_add hs ht))
  have he : prob ρ (pos ρ δ) (neg ρ δ) (exception (m := m)) ≤ (3/4)^m + (3/4)^m :=
    (prob_or_le hρ hp₀ hn₀ _ _).trans (add_le_add hf hc)
  have h := add_le_add hb (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (m : ℝ) + 1))
  obtain ⟨h₁, h₂⟩ := finite_error hρ hp₀ hn₀ m
  refine ⟨h₁.trans (h.trans (le_add_of_nonneg_right (by positivity))), ?_⟩
  refine (abs_sub_le _ (2 * (m : ℝ) * (1-ρ)^(m+1) +
    2^m * prob ρ (pos ρ δ) (neg ρ δ) (pairEvent (m := m))) _).trans
      (add_le_add (h₂.trans h) ?_)
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

end FiniteMath.Boundary.Cube
end
