module

public import Review.ExpansionProof.PolyStripsDefs

@[expose] public section

/-! # Polynomial losses in the transfer at the fair cutoff -/

noncomputable section
namespace FiniteMath.Boundary.Converse.PolyStrips

open Filter

variable {f g : ℕ → ℝ} {A B L : ℝ} {a b : ℕ}

/-- Each extra independent test inserts its exponential factor. A fixed
polynomial prefactor is paid by increasing the input order. -/
theorem scale (hf : Rapid B f) (hf₀ : ∀ t, 0 ≤ f t) (hA : 0 ≤ A)
    (C : ℝ) (D : ℕ)
    (h : ∀ᶠ t : ℕ in atTop, g t ≤ C * (t : ℝ)^D * (A^t * f t)) :
    Rapid (A*B) g := by
  intro k
  filter_upwards [hf (k+D+1), h, tendsto_natCast_atTop_atTop.eventually_ge_atTop C]
    with t ht he hC
  calc
    _ ≤ (t : ℝ)^k * ((t : ℝ) * (t : ℝ)^D * (A^t * f t)) := by
      refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
        (mul_nonneg (pow_nonneg hA _) (hf₀ t))
    _ = A^t * ((t : ℝ)^(k+D+1) * f t) := by rw [pow_add, pow_add]; ring
    _ ≤ A^t * B^t := mul_le_mul_of_nonneg_left ht (pow_nonneg hA _)
    _ = _ := (mul_pow _ _ _).symm

theorem shift (hf : Rapid B f) (hf₀ : ∀ t, 0 ≤ f t) (hB : 0 ≤ B) (hB' : B ≤ 1) :
    Rapid B (fun t => f (t+1)) := by
  intro k
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hf k)] with t ht
  refine le_trans ?_ (ht.trans (pow_le_pow_of_le_one hB hB' (Nat.le_succ _)))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ _)) _) (hf₀ _)

/-- The fresh-test mass in (15.1). -/
def threshold (L : ℝ) (D n : ℕ) : ℝ := L * ((n : ℝ)+1)^D * (1/2)^n

theorem threshold_nonneg (hL : 0 < L) (D n : ℕ) : 0 ≤ threshold L D n := by
  unfold threshold
  positivity

theorem tests (hf : Rapid (1/2) f) (hf₀ : ∀ t, 0 ≤ f t) (hL : 0 < L) (D r : ℕ) :
    Rapid ((1/2 : ℝ)^(r+1)) (fun n => f n * (threshold L D n)^r) := by
  rw [pow_succ]
  refine scale hf hf₀ (by positivity) ((L*2^D)^r) (D*r) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (n : ℝ)+1 ≤ 2*n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc
    _ ≤ f n * (L * (2*(n : ℝ))^D * (1/2)^n)^r := by
      unfold threshold
      exact mul_le_mul_of_nonneg_left (by gcongr) (hf₀ n)
    _ = _ := by
      rw [mul_pow (2 : ℝ), mul_pow, mul_pow, mul_pow L, mul_pow, ← pow_mul,
        ← pow_mul (1/2 : ℝ) n r, ← pow_mul (1/2 : ℝ) r n, Nat.mul_comm n r]
      ring

theorem placements (ha : 0 < a) (hb : 0 < b)
    (hf : Rapid B f) (hf₀ : ∀ t, 0 ≤ f t) :
    Rapid B (fun t => ((Nat.choose (t+a) (t+1) : ℝ) * Nat.choose (t+b) (t+1)) * f t) := by
  let r := (a-1)+(b-1)
  rw [← one_mul B]
  refine scale hf hf₀ zero_le_one (2^r) r ?_
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b] with t hta htb
  have hchoose (k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
      (Nat.choose (t+k) (t+1) : ℝ) ≤ (2*(t : ℝ))^(k-1) := by
    rw [← Nat.choose_symm (show t+1 ≤ t+k by omega), Nat.add_sub_add_left]
    exact_mod_cast (Nat.choose_le_pow (t+k) (k-1)).trans (Nat.pow_le_pow_left (by omega) _)
  rw [one_pow, one_mul, ← mul_pow, show r = (a-1)+(b-1) by rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hchoose a ha hta)
    (hchoose b hb htb) (by positivity) (by positivity)) (hf₀ t)

/-- A single predicted row multiplies the old base by exactly one half.
The number of possible labels and tables is polynomial at fixed s. -/
theorem predict (hf : Rapid B f) (hf₀ : ∀ t, 0 ≤ f t) (a b s : ℕ) :
    Rapid ((1/2)*B) (fun t =>
      ((t+a : ℕ) : ℝ)^(s+1) * 3^(3^s : ℕ) * ((1/2)^(t+b) * f t)) := by
  refine scale hf hf₀ (by norm_num) (2^(s+1) * 3^(3^s : ℕ)) (s+1) ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  have hta : ((t+a : ℕ) : ℝ) ≤ 2*t := by exact_mod_cast (show t+a ≤ 2*t by omega)
  have hd : (1/2 : ℝ)^(t+b) ≤ (1/2)^t :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpos := hf₀ t
  calc
    _ ≤ (2*(t : ℝ))^(s+1) * 3^(3^s : ℕ) * ((1/2)^t * f t) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end FiniteMath.Boundary.Converse.PolyStrips
end
