module

public import Review.MarginPairsProof.Column

@[expose] public section

/-! # The quotient of the two large binomial coefficients -/

noncomputable section
namespace MarginPairs
open Finset Filter
open scoped Real Topology

lemma stirling_log {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt π)| ≤ ε := by
  have h := (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  obtain ⟨N₀, h0⟩ := Metric.tendsto_atTop.1 h ε hε
  exact ⟨N₀, fun N hN => by simpa [Real.dist_eq] using (h0 N hN).le⟩

lemma central_log {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → ∀ p, η ≤ p → p ≤ 1 - η → (k : ℝ) = p * N → 0 < N ∧
      |Real.log (N.choose k) + k * Real.log p + ((N : ℝ) - k) * Real.log (1 - p) +
        Real.log (MarginCost.width p N)| ≤ ε := by
  obtain ⟨N₁, h1⟩ := stirling_log (show 0 < ε / 3 by positivity)
  obtain ⟨N₂, h2⟩ := exists_nat_ge ((N₁ + 1 : ℕ) / η)
  refine ⟨max N₂ (N₁ + 1), ?_⟩
  intro N k hN p p1 p2 hk
  have hN0 : 0 < N := by omega
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN0
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have n2 : ((N₁ + 1 : ℕ) : ℝ) ≤ η * N := by
    rw [div_le_iff₀ hη] at h2
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast (by omega : N₂ ≤ N)
    nlinarith
  have a1 : N₁ + 1 ≤ k := by
    have : ((N₁ + 1 : ℕ) : ℝ) ≤ k := by rw [hk]; exact n2.trans (by gcongr)
    exact_mod_cast this
  have b1 : N₁ + 1 + k ≤ N := by
    have : (((N₁ + 1 + k : ℕ)) : ℝ) ≤ N := by
      push_cast at n2 ⊢; rw [hk]
      have : η * N ≤ (1 - p) * N := by gcongr; linarith
      linarith
    exact_mod_cast this
  refine ⟨hN0, ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ N by omega)
  have a0 : 0 < k := by omega
  have b0 : 0 < b := by omega
  have cw := MarginCost.central_width a0 b0
  have ep : (k : ℝ) / (k + b : ℕ) = p := by rw [hk]; field_simp
  have eq : (b : ℝ) / (k + b : ℕ) = 1 - p := by
    rw [← ep]; push_cast at n0 ⊢; field_simp; ring
  have w := MarginCost.width_pos hη p1 p2 hN0
  have c0 : (0 : ℝ) < (k + b).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [ep] at cw
  unfold MarginCost.central at cw
  rw [ep, Nat.add_sub_cancel_left, eq] at cw
  have L := congrArg Real.log cw
  have sa := MarginCost.stirling_pos a0
  have sb := MarginCost.stirling_pos b0
  have sn := MarginCost.stirling_pos hN0
  have sp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  rw [Real.log_mul (by positivity) w.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul c0.ne' (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_mul sn.ne' sp.ne',
    Real.log_mul sa.ne' sb.ne'] at L
  have t1 := abs_le.1 (h1 (k + b) (by omega))
  have t2 := abs_le.1 (h1 k (by omega))
  have t3 := abs_le.1 (h1 b (by omega))
  have e : (((k + b : ℕ) : ℝ) - k) = b := by push_cast; ring
  rw [e, L, abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- The first quotient in the proof of Proposition 10.1 is close to exp(s n H). -/
theorem total_near {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) (s : ℕ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a : ℕ, (a : ℝ) = p * n →
        |Real.log ((m * n).choose (m * a)) - Real.log (((m - s) * n).choose ((m - s) * a)) +
          s * (a * Real.log p + ((n : ℝ) - a) * Real.log (1 - p))| ≤ ε := by
  obtain ⟨N₀, h0⟩ := central_log hη (show 0 < ε / 3 by positivity)
  obtain ⟨N₁, h1⟩ := exists_nat_ge ((s + 1 + 3 * s / ε) / lam)
  refine ⟨max N₀ (max N₁ 1), ?_⟩
  intro m n hn hm p p1 p2 a ha
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have big : (s : ℝ) + 1 + 3 * s / ε ≤ m := by
    rw [div_le_iff₀ hl] at h1
    have : (N₁ : ℝ) ≤ n := by exact_mod_cast (by omega : N₁ ≤ n)
    nlinarith
  have s0 : (0 : ℝ) ≤ 3 * s / ε := by positivity
  have sm : s + 1 ≤ m := by
    have : ((s + 1 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
  rw [Nat.add_sub_cancel_left]
  have M1 : 1 ≤ M := by omega
  have M0 : (0 : ℝ) < M := by exact_mod_cast M1
  have big' : 3 * s / ε ≤ M := by push_cast at big; linarith
  obtain ⟨-, x1⟩ := h0 ((s + M) * n) ((s + M) * a) (by nlinarith [show N₀ ≤ n by omega]) p p1 p2
    (by push_cast; rw [ha]; ring)
  obtain ⟨-, x2⟩ := h0 (M * n) (M * a) (by nlinarith [show N₀ ≤ n by omega]) p p1 p2
    (by push_cast; rw [ha]; ring)
  have v0 : 0 < p * (1 - p) := by have := MarginCost.variance_lower hη p1 p2; nlinarith
  have w : Real.log (MarginCost.width p ((s + M) * n)) - Real.log (MarginCost.width p (M * n)) =
      (Real.log ((s + M : ℕ) / M)) / 2 := by
    have pi0 := Real.pi_pos
    have p0 : 0 < p := by linarith
    have q0 : 0 < 1 - p := by linarith
    unfold MarginCost.width
    push_cast
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), ← sub_div,
      ← Real.log_div (by positivity) (by positivity)]
    congr 2
    field_simp
  have w1 : 0 ≤ Real.log ((s + M : ℕ) / M) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ M0]; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have w2 : Real.log ((s + M : ℕ) / M) ≤ ε / 3 := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have e : ((s + M : ℕ) : ℝ) / M - 1 = s / M := by push_cast; field_simp; ring
    rw [e, div_le_iff₀ M0]
    rw [div_le_iff₀ hε] at big'
    linarith
  obtain ⟨y1, y2⟩ := abs_le.1 x1
  obtain ⟨z1, z2⟩ := abs_le.1 x2
  push_cast at y1 y2 z1 z2 w w1 w2 ⊢
  rw [abs_le]
  constructor <;> nlinarith

end MarginPairs
