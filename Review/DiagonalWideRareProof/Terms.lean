module

public import Review.DiagonalWideRareProof.Change

@[expose] public section

/-! # Which term of display (transfer) dominates -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRare

/-- L^2 / n^4 is small against L / n^3. -/
theorem third {m n l : ℕ} {L ε : ℝ} (hε : 0 < ε) (hl : l ≤ m ^ 3) (m2 : 200 ≤ m) (mn : m ^ 6 ≤ n) (hm : 26 ≤ ε * m)
    (L0 : 0 ≤ L) (L2 : L ≤ 26 * l) : L ^ 2 / (n : ℝ) ^ 4 ≤ ε * (L / (n : ℝ) ^ 3) := by
  have mR : (200 : ℝ) ≤ m := by exact_mod_cast m2
  have m1 : (1 : ℝ) ≤ m := by linarith
  have mnR : (m : ℝ) ^ 6 ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) mnR
  have hlR : (l : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hl
  have k : L ≤ ε * n := by
    calc L ≤ 26 * (m : ℝ) ^ 3 := by linarith
      _ ≤ (ε * m) * (m : ℝ) ^ 3 := by gcongr
      _ = ε * (m : ℝ) ^ 4 := by ring
      _ ≤ ε * (m : ℝ) ^ 6 := by gcongr <;> norm_num [m1]
      _ ≤ _ := by gcongr
  rw [div_le_iff₀ (by positivity)]
  calc L ^ 2 = L * L := by ring
    _ ≤ (ε * n) * L := by gcongr
    _ = _ := by field_simp

theorem first {ε : ℝ} (hε : 0 < ε) : ∃ m₂ : ℕ, ∀ (m n : ℕ) (L : ℝ), m₂ ≤ m → 200 ≤ m → m ^ 6 ≤ n → 1 / 8 * (m : ℝ) ≤ L → L ≤ 26 * m →
    L / (n : ℝ) ^ 3 + L ^ 2 / (n : ℝ) ^ 4 ≤ ε * (m * √(1 + L) / (n : ℝ) ^ 3) ∧
    1 / 24 * (m * √(1 + L) / (n : ℝ) ^ 3) ≤ 1 / 4 * (uu m m / (n : ℝ) ^ 3) ∧
    4 * (uu m m / (n : ℝ) ^ 3) ≤ 24 * (m * √(1 + L) / (n : ℝ) ^ 3) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * 26 / ε ^ 2)
  refine ⟨N + 26, fun m n L h1 m2 mn La Lb => ?_⟩
  have mR : (200 : ℝ) ≤ m := by exact_mod_cast m2
  have m1 : (1 : ℝ) ≤ m := by linarith
  have mnR : (m : ℝ) ^ 6 ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) mnR
  have L0 : 0 ≤ L := by linarith
  have s2 := Real.sq_sqrt (show 0 ≤ 1 + L by linarith)
  have s0 := Real.sqrt_nonneg (1 + L)
  have r2 := Real.sq_sqrt (show (0 : ℝ) ≤ m by linarith)
  have r1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 m1
  set s := √(1 + L) with hs
  set r := √(m : ℝ) with hr
  have sr : s ≤ 6 * r := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, s2, r2]; linarith
  have rs : r ≤ 3 * s := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, s2, r2]; linarith
  have ue : uu m m = m * r + m := rfl
  have big : 4 * 26 ≤ m * ε ^ 2 := by
    have : 4 * 26 / ε ^ 2 ≤ m := hN.trans (by exact_mod_cast (by omega : N ≤ m))
    rwa [div_le_iff₀ (by positivity)] at this
  have small : L ≤ ε / 2 * (m * s) := by
    have a : √L ≤ ε / 2 * m := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, Lb.trans ?_⟩
      nlinarith
    have b : √L ≤ s := Real.sqrt_le_sqrt (by linarith)
    calc L = √L * √L := (Real.mul_self_sqrt L0).symm
      _ ≤ (ε / 2 * m) * s := mul_le_mul a b (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have t := third (l := m) one_pos (Nat.le_self_pow (by norm_num) m) m2 mn (by linarith) L0 Lb
  refine ⟨?_, ?_, ?_⟩
  · calc L / (n : ℝ) ^ 3 + L ^ 2 / (n : ℝ) ^ 4 ≤ 2 * (L / (n : ℝ) ^ 3) := by linarith
      _ ≤ 2 * (ε / 2 * (m * s) / (n : ℝ) ^ 3) := by gcongr
      _ = _ := by ring
  · calc 1 / 24 * (m * s / (n : ℝ) ^ 3) ≤ 1 / 24 * (m * (6 * r) / (n : ℝ) ^ 3) := by gcongr
      _ = 1 / 4 * (m * r / (n : ℝ) ^ 3) := by ring
      _ ≤ _ := by rw [ue]; gcongr; linarith
  · calc 4 * (uu m m / (n : ℝ) ^ 3) ≤ 4 * (m * (2 * (3 * s)) / (n : ℝ) ^ 3) := by
          rw [ue]; gcongr
          have := mul_le_mul_of_nonneg_left (show r + 1 ≤ 2 * (3 * s) by linarith) (by linarith : (0 : ℝ) ≤ m)
          linarith
      _ = _ := by ring

theorem second {ε : ℝ} (hε : 0 < ε) : ∃ m₂ : ℕ, ∀ (m n : ℕ) (L : ℝ), m₂ ≤ m → 200 ≤ m → m ^ 6 ≤ n →
    1 / 8 * ((m ^ 3 : ℕ) : ℝ) ≤ L → L ≤ 26 * ((m ^ 3 : ℕ) : ℝ) →
    m * √(1 + L) / (n : ℝ) ^ 3 + L ^ 2 / (n : ℝ) ^ 4 ≤ ε * (L / (n : ℝ) ^ 3) ∧
    1 / 104 * (L / (n : ℝ) ^ 3) ≤ 1 / 4 * (uu m (m ^ 3) / (n : ℝ) ^ 3) ∧
    4 * (uu m (m ^ 3) / (n : ℝ) ^ 3) ≤ 64 * (L / (n : ℝ) ^ 3) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((96 / ε) ^ 2 + 52 / ε)
  refine ⟨N, fun m n L h1 m2 mn La Lb => ?_⟩
  have mR : (200 : ℝ) ≤ m := by exact_mod_cast m2
  have m1 : (1 : ℝ) ≤ m := by linarith
  have mnR : (m : ℝ) ^ 6 ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) mnR
  have hNm : (96 / ε) ^ 2 + 52 / ε ≤ m := hN.trans (by exact_mod_cast h1)
  have w1 : 26 ≤ ε / 2 * m := by
    have : 52 / ε ≤ m := by have := sq_nonneg (96 / ε); linarith
    rw [div_le_iff₀ hε] at this; linarith
  have t0 : 0 ≤ L := le_trans (by positivity) La
  have t := third (l := m ^ 3) (half_pos hε) le_rfl m2 mn w1 t0 Lb
  push_cast at La Lb
  have r2 := Real.sq_sqrt (show (0 : ℝ) ≤ m by linarith)
  have r1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 m1
  have w2 : 96 ≤ ε * √(m : ℝ) := by
    have : 96 / ε ≤ √(m : ℝ) := Real.le_sqrt_of_sq_le (by have : 0 ≤ 52 / ε := by positivity
                                                          linarith)
    rwa [div_le_iff₀' hε] at this
  set r := √(m : ℝ) with hr
  have m3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ m1
  have rm : r ≤ m := by nlinarith
  have s3 : √((m ^ 3 : ℕ) : ℝ) = m * r := by
    push_cast
    rw [show (m : ℝ) ^ 3 = (m * r) ^ 2 by rw [mul_pow, r2]; ring, Real.sqrt_sq (by positivity)]
  have ue : uu m (m ^ 3) = m * (m * r) + (m : ℝ) ^ 3 := by unfold uu; rw [s3]; push_cast; rfl
  have s1 : √(1 + L) ≤ 6 * (m * r) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc 1 + L ≤ 36 * (m : ℝ) ^ 3 := by linarith
      _ = _ := by rw [mul_pow, mul_pow, r2]; ring
  refine ⟨?_, ?_, ?_⟩
  · have k : m * √(1 + L) ≤ ε / 2 * L := by
      calc m * √(1 + L) ≤ m * (6 * (m * r)) := by gcongr
        _ = 1 / 16 * (96 * r) * (m : ℝ) ^ 2 := by ring
        _ ≤ 1 / 16 * (ε * r * r) * (m : ℝ) ^ 2 := by gcongr
        _ = ε / 2 * (1 / 8 * (r ^ 2 * (m : ℝ) ^ 2)) := by ring
        _ = ε / 2 * (1 / 8 * (m : ℝ) ^ 3) := by rw [r2]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ ε / 2 * L / (n : ℝ) ^ 3 + ε / 2 * (L / (n : ℝ) ^ 3) := by gcongr
      _ = _ := by ring
  · calc 1 / 104 * (L / (n : ℝ) ^ 3) ≤ 1 / 104 * (26 * (m : ℝ) ^ 3 / (n : ℝ) ^ 3) := by gcongr
      _ = 1 / 4 * ((m : ℝ) ^ 3 / (n : ℝ) ^ 3) := by ring
      _ ≤ _ := by rw [ue]; gcongr; have : 0 ≤ (m : ℝ) * (m * r) := by positivity
                  linarith
  · calc 4 * (uu m (m ^ 3) / (n : ℝ) ^ 3) ≤ 4 * ((m * (m * m) + (m : ℝ) ^ 3) / (n : ℝ) ^ 3) := by rw [ue]; gcongr
      _ = 64 * (1 / 8 * (m : ℝ) ^ 3 / (n : ℝ) ^ 3) := by ring
      _ ≤ _ := by gcongr

end DiagonalRare
