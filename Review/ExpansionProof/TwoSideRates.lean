module

public import Review.ExpansionProof.SquareRates

@[expose] public section

/-! # Exponential estimates for successive row exposures and the final two strips -/

noncomputable section
namespace FiniteMath.Boundary.TwoSide

open Filter
open scoped Topology

variable {a b m n J : ℕ} {ξ β θ z : ℝ}

/-- Removing at most J coordinates costs a factor independent of n. -/
theorem shifted_pow (hθ : 0 < θ) (hθ' : θ ≤ 1) (h : n ≤ m + J) :
    θ^m ≤ (θ^J)⁻¹ * θ^n := by
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hθ _), ← pow_add]
  exact pow_le_pow_of_le_one hθ.le hθ' h

/-- A common threshold βⁿ works at every bounded shift of the input length. -/
theorem eventually_threshold (hθ : 0 < θ) (hθ' : θ ≤ 1) (hβ : θ < β) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m+J → θ^m ≤ β^n := by
  filter_upwards [Square.eventually_poly_mul_pow hθ.le hβ ((θ^J)⁻¹) 0] with n hn m hm
  exact (shifted_pow hθ hθ' hm).trans (by simpa only [pow_zero, mul_one] using hn.le)

/-- At each exposure pay two exceptional probabilities and a polynomial
union of head events. The induction uses 7/8 against a head cost of 3/4. -/
theorem eventually_step (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (j J H : ℕ) (hj : ξ < (7/8 : ℝ)^(j+1)) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n → n ≤ m+J →
      2 * ξ^m + (((H : ℝ)+1) * (m : ℝ)^H) *
        ((3/4 : ℝ)^m * ((7/8 : ℝ)^j)^n) ≤ ((7/8 : ℝ)^(j+1))^n := by
  have hc : (3/4 : ℝ) * (7/8)^j < (7/8)^(j+1) := by
    rw [pow_succ, mul_comm (3/4 : ℝ)]
    exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  filter_upwards [Square.eventually_poly_mul_pow hξ.le hj (4 * (ξ^J)⁻¹) 0,
    Square.eventually_poly_mul_pow (by positivity) hc
      (2 * ((H : ℝ)+1) * ((3/4 : ℝ)^J)⁻¹) H] with n he hh m hmn hn
  have he' : 2 * (2 * ξ^m) ≤ ((7/8 : ℝ)^(j+1))^n := by
    calc
      _ ≤ 2 * (2 * ((ξ^J)⁻¹ * ξ^n)) := by
        gcongr
        exact shifted_pow hξ hξ' hn
      _ = 4 * (ξ^J)⁻¹ * (n : ℝ)^0 * ξ^n := by ring
      _ ≤ _ := he.le
  have hh' : 2 * ((((H : ℝ)+1) * (m : ℝ)^H) *
      ((3/4 : ℝ)^m * ((7/8 : ℝ)^j)^n)) ≤ ((7/8 : ℝ)^(j+1))^n := by
    calc
      _ ≤ 2 * ((((H : ℝ)+1) * (n : ℝ)^H) *
          ((((3/4 : ℝ)^J)⁻¹ * (3/4)^n) * ((7/8 : ℝ)^j)^n)) := by
        have h := shifted_pow (θ := (3/4 : ℝ)) (by norm_num) (by norm_num) hn
        gcongr
      _ = 2 * ((H : ℝ)+1) * ((3/4 : ℝ)^J)⁻¹ * (n : ℝ)^H *
          ((3/4 : ℝ) * (7/8)^j)^n := by rw [mul_pow]; ring
      _ ≤ _ := hh.le
  linarith only [he', hh']

/-- Choose the fresh-test slack after the square saving. This works for d = 0. -/
theorem exists_strip_base {γ : ℝ} (hγ : γ < 1/2) (d : ℕ) :
    ∃ β : ℝ, 1/2 < β ∧ β < 1 ∧ γ * β^d < (1/2 : ℝ)^(d+1) := by
  have h : γ * (1/2 : ℝ)^d < (1/2 : ℝ)^(d+1) := by
    rw [pow_succ, mul_comm γ]
    exact mul_lt_mul_of_pos_left hγ (by positivity)
  have hcont : Continuous (fun x : ℝ => γ * x^d) := continuous_const.mul (continuous_pow d)
  have h₁ : ∀ᶠ x in 𝓝[>] (1/2 : ℝ), 1/2 < x := self_mem_nhdsWithin
  have h₂ : ∀ᶠ x in 𝓝[>] (1/2 : ℝ), x < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  have h₃ : ∀ᶠ x in 𝓝[>] (1/2 : ℝ), γ * x^d < (1/2 : ℝ)^(d+1) :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const h
  exact (h₁.and (h₂.and h₃)).exists

/-- Count the spanning sets by their complements, then absorb both polynomials. -/
theorem eventually_union {c : ℝ} (hz : 0 < z) (hzc : z < c)
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ t : ℕ in atTop,
      ((Nat.choose (t+a) (t+1) : ℝ) * Nat.choose (t+b) (t+1)) *
        (3 * z^(t+1)) ≤ c^t := by
  let d := (a-1) + (b-1)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b,
    Square.eventually_poly_mul_pow hz.le hzc (3 * z * 2^d) d] with t hta htb ht
  have hchoose (k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
      (Nat.choose (t+k) (t+1) : ℝ) ≤ (2 * (t : ℝ))^(k-1) := by
    rw [← Nat.choose_symm (show t+1 ≤ t+k by omega), Nat.add_sub_add_left]
    exact_mod_cast (Nat.choose_le_pow (t+k) (k-1)).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ ((2 * (t : ℝ))^(a-1) * (2 * (t : ℝ))^(b-1)) * (3 * z^(t+1)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hchoose _ ha hta)
        (hchoose _ hb htb) (by positivity) (by positivity)) (by positivity)
    _ = 3 * z * 2^d * (t : ℝ)^d * z^t := by
      rw [← pow_add, mul_pow, pow_succ]
      unfold d
      ring
    _ ≤ _ := ht.le

end FiniteMath.Boundary.TwoSide
end
