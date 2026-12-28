module

public import Review.MarginCostProof.Exact
public import Review.MarginCostProof.Rate
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-! # The central binomial probability

Stirling's formula, uniformly for densities away from zero and one, and the
effect of a deviation of smaller order than the square root of the length. -/

noncomputable section
namespace MarginCost
open Finset Filter
open scoped Real Topology

lemma factorial_stirling {N : ℕ} (hN : 0 < N) :
    (N.factorial : ℝ) = Stirling.stirlingSeq N * (Real.sqrt (2 * N) * (N / Real.exp 1) ^ N) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Stirling.stirlingSeq
  field_simp

lemma stirling_pos {N : ℕ} (hN : 0 < N) : 0 < Stirling.stirlingSeq N :=
  lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hN.ne')

/-- The exact correction to the local limit is a ratio of Stirling factors. -/
lemma central_width {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    central (a + b) a * width (a / (a + b : ℕ)) (a + b) =
      Stirling.stirlingSeq (a + b) * Real.sqrt π /
        (Stirling.stirlingSeq a * Stirling.stirlingSeq b) := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have sa := stirling_pos ha
  have sb := stirling_pos hb
  have n0 : (0 : ℝ) < (a + b : ℕ) := by push_cast; positivity
  have pi0 := Real.pi_pos
  have ch : ((a + b).choose a : ℝ) = (a + b).factorial / (a.factorial * b.factorial) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at this
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast this
  have wd : width (a / (a + b : ℕ)) (a + b) = Real.sqrt π * Real.sqrt (2 * a) * Real.sqrt (2 * b) /
      Real.sqrt (2 * (a + b : ℕ)) := by
    unfold width
    rw [eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by
      push_cast
      have : (0 : ℝ) ≤ 1 - a / (a + b) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
      positivity), ← Real.sqrt_mul pi0.le,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  unfold central
  rw [wd, ch, factorial_stirling (by omega : 0 < a + b), factorial_stirling ha, factorial_stirling hb,
    Nat.add_sub_cancel_left]
  have q1 : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have q2 : 0 < Real.sqrt (2 * b) := Real.sqrt_pos.2 (by positivity)
  have q3 : 0 < Real.sqrt (2 * (a + b : ℕ)) := Real.sqrt_pos.2 (by positivity)
  set A := Real.sqrt (2 * a)
  set B := Real.sqrt (2 * b)
  set D := Real.sqrt (2 * (a + b : ℕ))
  set N : ℝ := ((a + b : ℕ) : ℝ)
  set E := Real.exp 1
  have E0 : 0 < E := Real.exp_pos 1
  rw [div_pow, div_pow, div_pow, div_pow, div_pow, pow_add, pow_add]
  field_simp

lemma stirling_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Stirling.stirlingSeq N ≤ Real.exp ε * Real.sqrt π := by
  have s : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have : Real.sqrt π < Real.exp ε * Real.sqrt π := by
    have := Real.add_one_lt_exp hε.ne'
    nlinarith
  exact (Stirling.tendsto_stirlingSeq_sqrt_pi.eventually (gt_mem_nhds this)).mono fun _ h => h.le

/-- The probability of the integer mean is close to the reciprocal width. -/
theorem central_rate {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N a : ℕ, N₀ ≤ N → η * N ≤ a → a ≤ (1 - η) * N →
      Real.exp (-ε) * (width (a / N) N)⁻¹ ≤ central N a := by
  obtain ⟨N₁, h1⟩ := eventually_atTop.1 (stirling_near (half_pos hε))
  obtain ⟨N₂, h2⟩ := exists_nat_ge ((N₁ + 1 : ℕ) / η)
  refine ⟨max N₂ 1, ?_⟩
  intro N a hN ha hb
  have n0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have n2 : ((N₁ + 1 : ℕ) : ℝ) ≤ η * N := by
    rw [div_le_iff₀ hη] at h2
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast (by omega : N₂ ≤ N)
    nlinarith
  have a1 : N₁ + 1 ≤ a := by exact_mod_cast n2.trans ha
  have b1 : N₁ + 1 + a ≤ N := by
    have : (((N₁ + 1 + a : ℕ)) : ℝ) ≤ N := by push_cast at n2 ⊢; linarith
    exact_mod_cast this
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ N by omega)
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have cw := central_width a0 b0
  have sa := stirling_pos a0
  have sb := stirling_pos b0
  have ta := h1 a (by omega)
  have tb := h1 b (by omega)
  have tn := Stirling.sqrt_pi_le_stirlingSeq (n := a + b) (by omega)
  have s : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have wp : 0 < width (a / (a + b : ℕ)) (a + b) := by
    apply width_pos (η := η) hη
    · rw [le_div_iff₀ n0]; exact ha
    · rw [div_le_iff₀ n0]; exact hb
    · omega
  rw [← div_eq_mul_inv, div_le_iff₀ wp, cw, le_div_iff₀ (by positivity)]
  calc Real.exp (-ε) * (Stirling.stirlingSeq a * Stirling.stirlingSeq b)
      ≤ Real.exp (-ε) * ((Real.exp (ε / 2) * Real.sqrt π) * (Real.exp (ε / 2) * Real.sqrt π)) := by
        gcongr
    _ = (Real.exp (-ε) * (Real.exp (ε / 2) * Real.exp (ε / 2))) * (Real.sqrt π * Real.sqrt π) := by ring
    _ = Real.sqrt π * Real.sqrt π := by
        rw [← Real.exp_add, ← Real.exp_add]
        rw [show -ε + (ε / 2 + ε / 2) = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ _ := by gcongr

/-- Changing the parameter costs the squared deviation. -/
lemma tilt {M t : ℕ} (hM : 0 < M) (htM : t ≤ M) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Real.exp (-((t - p * M) ^ 2 / M / (p * (1 - p)))) * ((t / M : ℝ) ^ t * ((M - t : ℕ) / M : ℝ) ^ (M - t)) ≤
      p ^ t * (1 - p) ^ (M - t) := by
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  have q0 : 0 < 1 - p := by linarith
  have one : ∀ (x q : ℝ), 0 ≤ x → 0 < q → Real.exp (-(x / q - 1)) * x ≤ q := by
    intro x q hx hq
    have := Real.add_one_le_exp (x / q - 1)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc x = (x / q - 1 + 1) * q := by field_simp; ring
      _ ≤ _ := by gcongr
  have c : ((M - t : ℕ) : ℝ) = M - t := Nat.cast_sub htM
  have a := pow_le_pow_left₀ (by positivity) (one (t / M) p (by positivity) hp) t
  have b := pow_le_pow_left₀ (by positivity) (one ((M - t : ℕ) / M) (1 - p) (by positivity) q0) (M - t)
  refine le_trans (le_of_eq ?_) (mul_le_mul a b (by positivity) (by positivity))
  rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  have : Real.exp (-((t - p * M) ^ 2 / M / (p * (1 - p)))) =
      Real.exp (t * -((t / M : ℝ) / p - 1)) * Real.exp ((M - t : ℕ) * -(((M - t : ℕ) / M : ℝ) / (1 - p) - 1)) := by
    rw [← Real.exp_add, c]
    congr 1
    field_simp
    ring
  rw [this]; ring

/-- Binomial probabilities near the mean. -/
theorem local_rate {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ > 0, ∃ M₀ : ℕ, ∀ M t : ℕ, M₀ ≤ M → ∀ p, η ≤ p → p ≤ 1 - η →
      |(t : ℝ) - p * M| ≤ δ * Real.sqrt M → t ≤ M ∧
      Real.exp (-ε) * (width p M)⁻¹ ≤ M.choose t * (p ^ t * (1 - p) ^ (M - t)) := by
  obtain ⟨N₀, h0⟩ := central_rate (half_pos hη) (show 0 < ε / 3 by positivity)
  set δ := min 1 (ε * η / 6) with hδ
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ ≤ ε * η / 6 := min_le_right _ _
  obtain ⟨N₁, h1⟩ := exists_nat_ge ((2 / η) ^ 2)
  refine ⟨δ, d0, max N₀ (max N₁ 1), ?_⟩
  intro M t hM p p1 p2 ht
  have m1 : 0 < M := by omega
  have m0 : (0 : ℝ) < M := by exact_mod_cast m1
  have s0 : 0 < Real.sqrt M := Real.sqrt_pos.2 m0
  have ss : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt m0.le
  have v := variance_lower hη p1 p2
  have v0 : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) v
  have big : 2 / η ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    exact h1.trans (by exact_mod_cast (by omega : N₁ ≤ M))
  have big' : 1 ≤ η / 2 * Real.sqrt M := by
    rw [div_le_iff₀ hη] at big; linarith
  have root : Real.sqrt M ≤ η / 2 * M := by
    calc Real.sqrt M ≤ (η / 2 * Real.sqrt M) * Real.sqrt M := by nlinarith
      _ = _ := by rw [mul_assoc, ss]
  have dev : |(t : ℝ) - p * M| ≤ η / 2 * M := by
    calc _ ≤ _ := ht
      _ ≤ 1 * Real.sqrt M := by gcongr
      _ ≤ _ := by linarith
  have dv := abs_le.1 dev
  have t1 : η / 2 * M ≤ t := by nlinarith [dv.1]
  have t2 : (t : ℝ) ≤ (1 - η / 2) * M := by nlinarith [dv.2]
  have htM : t ≤ M := by
    have : (t : ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  refine ⟨htM, ?_⟩
  have C := h0 M t (by omega) t1 t2
  -- the width at the empirical density
  have qd : |(t : ℝ) / M - p| ≤ δ := by
    have : (t : ℝ) / M - p = (t - p * M) / M := by field_simp
    rw [this, abs_div, abs_of_pos m0, div_le_iff₀ m0]
    refine ht.trans ?_
    have : Real.sqrt M ≤ M := by nlinarith
    gcongr
  have qdv := abs_le.1 qd
  have vv : (t / M : ℝ) * (1 - t / M) ≤ Real.exp (2 * (ε / 3)) * (p * (1 - p)) := by
    have a1 : (t / M : ℝ) * (1 - t / M) ≤ p * (1 - p) + δ := by
      have h : (t / M : ℝ) * (1 - t / M) - p * (1 - p) = (t / M - p) * (1 - p - t / M) := by ring
      have r1 : |1 - p - (t / M : ℝ)| ≤ 1 := by
        have u0 : (0 : ℝ) ≤ t / M := by positivity
        have u1 : (t / M : ℝ) ≤ 1 := (div_le_one m0).2 (by exact_mod_cast htM)
        rw [abs_le]; constructor <;> linarith
      have : (t / M - p : ℝ) * (1 - p - t / M) ≤ δ * 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; gcongr
      linarith
    have := Real.add_one_le_exp (2 * (ε / 3))
    have : (2 * (ε / 3) + 1) * (p * (1 - p)) ≤ Real.exp (2 * (ε / 3)) * (p * (1 - p)) := by gcongr
    have : ε * (η * (1 / 2)) ≤ ε * (p * (1 - p)) := by gcongr
    linarith
  have ww : width (t / M) M ≤ Real.exp (ε / 3) * width p M := by
    unfold width
    have : Real.exp (ε / 3) = Real.sqrt (Real.exp (2 * (ε / 3))) := by
      rw [two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [this, ← Real.sqrt_mul (Real.exp_pos _).le]
    apply Real.sqrt_le_sqrt
    calc _ ≤ 2 * π * (Real.exp (2 * (ε / 3)) * (p * (1 - p))) * M := by
          have := Real.pi_pos
          gcongr
      _ = _ := by ring
  have w1 : 0 < width (t / M) M := by
    apply width_pos (η := η / 2) (half_pos hη) _ _ m1
    · rw [le_div_iff₀ m0]; exact t1
    · rw [div_le_iff₀ m0]; exact t2
  have w0 := width_pos hη p1 p2 m1
  have tl := tilt m1 htM (by linarith) (show p < 1 by linarith)
  have sm : (t - p * M : ℝ) ^ 2 / M / (p * (1 - p)) ≤ ε / 3 := by
    have a1 : (t - p * M : ℝ) ^ 2 ≤ δ ^ 2 * M := by
      rw [← sq_abs]
      calc _ ≤ (δ * Real.sqrt M) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, sq (Real.sqrt M), ss]
    rw [div_le_iff₀ v0, div_le_iff₀ m0]
    refine a1.trans ?_
    gcongr
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ 1 * (ε * η / 6) := by gcongr
      _ = ε / 3 * (η * (1 / 2)) := by ring
      _ ≤ _ := by gcongr
  have iw : Real.exp (-(ε / 3)) * (width p M)⁻¹ ≤ (width (t / M) M)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ w0, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ w1,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    exact ww
  calc Real.exp (-ε) * (width p M)⁻¹
      = Real.exp (-(ε / 3)) * (Real.exp (-(ε / 3)) * (Real.exp (-(ε / 3)) * (width p M)⁻¹)) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-(ε / 3)) * (Real.exp (-(ε / 3)) * (width (t / M) M)⁻¹) := by gcongr
    _ ≤ Real.exp (-(ε / 3)) * central M t := by gcongr
    _ ≤ Real.exp (-((t - p * M) ^ 2 / M / (p * (1 - p)))) * central M t := by
        have : 0 ≤ central M t := by unfold central; positivity
        gcongr
    _ = M.choose t * (Real.exp (-((t - p * M) ^ 2 / M / (p * (1 - p)))) *
          ((t / M : ℝ) ^ t * ((M - t : ℕ) / M : ℝ) ^ (M - t))) := by unfold central; ring
    _ ≤ _ := by gcongr

end MarginCost
