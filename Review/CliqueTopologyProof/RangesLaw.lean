module

public import Review.CliqueTopologyProof.RangesSound
public import Review.CliqueTopologyProof.RangesData
public import Review.CliqueTopologyProof.OrderLaw
public import Mathlib.Tactic.Qify

@[expose] public section

/-! # The explicit ranges

Up to 67959 points the certificates serve all targets. From 67960 points on the theorem on the
interval is enough. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

/-- The number `r(n)`, for `n ≥ 515`. -/
def rate (n : ℕ) : ℚ :=
  if n < 736 then 3/4 else if n < 1699 then 4/5 else if n < 3900 then 9/10 else 19/20

theorem rate_cases {n z : ℕ} (h : (z : ℚ) ≤ rate n * n) :
    (n < 736 ∧ 4*z ≤ 3*n) ∨ (736 ≤ n ∧ n < 1699 ∧ 5*z ≤ 4*n) ∨
      (1699 ≤ n ∧ n < 3900 ∧ 10*z ≤ 9*n) ∨ (3900 ≤ n ∧ 20*z ≤ 19*n) := by
  unfold rate at h
  split_ifs at h with h1 h2 h3
  · exact .inl ⟨h1, by exact_mod_cast (by linarith : (4*z : ℚ) ≤ 3*n)⟩
  · exact .inr (.inl ⟨by omega, h2, by exact_mod_cast (by linarith : (5*z : ℚ) ≤ 4*n)⟩)
  · exact .inr (.inr (.inl ⟨by omega, h3, by exact_mod_cast (by linarith : (10*z : ℚ) ≤ 9*n)⟩))
  · exact .inr (.inr (.inr ⟨by omega, by exact_mod_cast (by linarith : (20*z : ℚ) ≤ 19*n)⟩))

/-! ## At least 67960 points -/

theorem reserve_small {N : ℕ} (hN : 19 ≤ N) : orderReserve 1 N N ≤ 3*N^2 + 452*N + 800 := by
  have e : orderOverhead 1 N = 2*N+11 := by unfold orderOverhead; omega
  unfold orderReserve
  rw [e]
  have : N*(N+1+2*(2*N+11))/(2*1) ≤ 3*N^2 + 12*N := by
    apply Nat.div_le_of_le_mul
    nlinarith
  omega

theorem power_large {N : ℕ} (hN : 19 ≤ N) : 20*(3*N^2 + 452*N + 800) ≤ 2^(N-1) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ N hN ih =>
    have h : 2^(N+1-1) = 2*2^(N-1) := by
      rw [show N+1-1 = (N-1)+1 by omega, pow_succ]
      ring
    rw [h]
    nlinarith

/-- For `n ≥ 67960` the reserve is at most `n/20`, with `s = 1`. -/
theorem large_n {n : ℕ} (hn : 67960 ≤ n) :
    ∃ g N, 0 < g ∧ 0 < N ∧ N ≤ 2^g ∧ n ≤ 2^N ∧ 20*orderReserve 1 g N ≤ n := by
  rcases Nat.lt_or_ge (2^17) n with h | h
  · rcases Nat.lt_or_ge (2^18) n with h' | h'
    · have h1 := Nat.pow_pred_clog_lt_self 2 (x := n) (by omega)
      have h2 : 19 ≤ Nat.clog 2 n := by
        by_contra! hlt
        have := (Nat.le_pow_clog one_lt_two n).trans
          (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp hlt))
        omega
      refine ⟨Nat.clog 2 n, Nat.clog 2 n, by omega, by omega, Nat.lt_two_pow_self.le,
        Nat.le_pow_clog one_lt_two n, ?_⟩
      exact ((Nat.mul_le_mul_left 20 (reserve_small h2)).trans (power_large h2)).trans h1.le
    · refine ⟨5, 18, by decide, by decide, by decide, h', ?_⟩
      rw [show orderReserve 1 5 18 = 3439 by decide]
      omega
  · refine ⟨5, 17, by decide, by decide, by decide, h, ?_⟩
    rw [show orderReserve 1 5 17 = 3398 by decide]
    omega

/-! ## The theorem -/

theorem range_orders {n y : ℕ} (hn : 515 ≤ n) (hy : n < y) (h : (Nat.log 2 y : ℚ) ≤ rate n * n) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  have key := rate_cases h
  rcases Nat.lt_or_ge n (2*Nat.log 2 y) with hz | hz
  · rcases Nat.lt_or_ge n 67960 with small | large
    · obtain ⟨p, hp, h1, h2⟩ := cover_sound Ranges.plans_cover (Nat.log 2 y) (by omega) (by omega)
      refine good_sound (List.all_eq_true.mp Ranges.plans_good p hp) h1 h2 ?_ hz rfl
      unfold Ranges.least
      simp only [Bool.cond_eq_ite, Nat.ble_eq]
      split_ifs <;> omega
    · obtain ⟨g, N, hg, hN, hNg, hnN, hQ⟩ := large_n large
      exact order_interval one_pos hg hN hNg hnN hy (by omega)
  · exact (small_orders (by omega)).2 n hz hy

/-- The theorem on explicit ranges, as in the paper. -/
theorem explicit_ranges {n : ℕ} (hn : 515 ≤ n) :
    (∀ y, n < y → (Nat.log 2 y : ℚ) ≤ rate n * n →
      ∃ P : PartialOrder (Fin n), antichainCount P = y) ∧
    (2:ℝ)^((rate n * n : ℚ) : ℝ) < firstMissing n := by
  refine ⟨fun y hy h => range_orders hn hy h, ?_⟩
  obtain ⟨h2, hf⟩ := (first_least n).1
  have large : n+1 < firstMissing n := by
    by_contra! h
    exact hf (T_sup (by omega) (.inr ⟨h2, h⟩))
  have room : rate n * n < (Nat.log 2 (firstMissing n) : ℚ) := by
    by_contra! h
    refine hf (T_sup (by omega) (.inl ?_))
    rw [T₀_eq]
    exact range_orders hn (by omega) h
  calc (2:ℝ)^((rate n * n : ℚ) : ℝ) < 2^((Nat.log 2 (firstMissing n):ℕ):ℝ) := by
        refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
        exact_mod_cast room
    _ ≤ firstMissing n := by
        rw [Real.rpow_natCast]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)

theorem table_pairs : (Ranges.tablePlans.map fun p => (p.1, p.2.1)) =
    [(512, 381), (1024, 875), (1153, 992), (2048, 1877), (4096, 3908), (8192, 7988), (16384, 16152),
      (65536, 65278)] := by decide +kernel

/-- The table, as in the paper. -/
theorem table : ∀ p ∈ [(512, 381), (1024, 875), (1153, 992), (2048, 1877), (4096, 3908),
      (8192, 7988), (16384, 16152), (65536, 65278)],
    ∀ y, p.1 < y → y < 2^p.2 → ∃ P : PartialOrder (Fin p.1), antichainCount P = y := by
  intro p hp y h1 h2
  rw [← table_pairs] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have good := List.all_eq_true.mp Ranges.table_good q hq
  rw [Bool.and_eq_true] at good
  have h1 : q.1 < y := h1
  have h3 : Nat.log 2 y < q.2.1 := Nat.log_lt_of_lt_pow (by omega) h2
  rcases Nat.lt_or_ge q.1 (2*Nat.log 2 y) with hz | hz
  · obtain ⟨r, hr, h4, h5⟩ := cover_sound (eq_of_beq good.1) (Nat.log 2 y) (by omega) h3
    exact goodFor_sound (List.all_eq_true.mp good.2 r hr) h4 h5 rfl
  · exact (small_orders (by omega)).2 q.1 hz h1

end CliqueTopology
