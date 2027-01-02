module

public import Review.DiagonalSecondProof.Evaluate

@[expose] public section

/-! # The normalized permanents of two binary tables with the same margins

pf T = pf T' (1 + (t4 - t4')/8 + (t6 - t6')/12 - (K3 - K3')/3) + O(n^(-5/2) + |t4 - t4'| / n). -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open scoped Classical Nat

variable {A : ℝ} {x : Ctx}

/-- The size of the relative change. -/
theorem parts (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Ctx) (T' : Matrix (Fin x.n) (Fin x.n) ℝ), Ok A x → Ok A (tab x T') →
    |(tS x 4 - tS (tab x T') 4) / 8| ≤ c * x.s ^ 2 ∧
    |(tS x 6 - tS (tab x T') 6) / 12 - (K3 x - K3 (tab x T')) / 3| ≤ c * x.s ^ 4 := by
  refine ⟨|A| ^ 4 + 2 * |A| ^ 6, by positivity, fun x T' hx hy => ?_⟩
  have hs := hx.s0; have hA := hx.A1; have hnn := hx.ns
  rw [abs_of_nonneg (by linarith : 0 ≤ A)]
  have tx4 := tS_le hx 3; have ty4 := tS_le hy 3
  have tx6 := tS_le hx 5; have ty6 := tS_le hy 5
  have kx := K3_le hx; have ky := K3_le hy
  change |tS (tab x T') (3 + 1)| ≤ 2 * x.n * (A * x.s) ^ (3 + 1) at ty4
  change |tS (tab x T') (5 + 1)| ≤ 2 * x.n * (A * x.s) ^ (5 + 1) at ty6
  change |K3 (tab x T')| ≤ 2 * x.n * ((A * x.s) ^ 2 * (A ^ 4 * x.s ^ 4)) at ky
  have q4 : 2 * x.n * (A * x.s) ^ (3 + 1) = 2 * A ^ 4 * x.s ^ 2 := by linear_combination 2 * A ^ 4 * x.s ^ 2 * hnn
  have q6 : 2 * x.n * (A * x.s) ^ (5 + 1) = 2 * A ^ 6 * x.s ^ 4 := by linear_combination 2 * A ^ 6 * x.s ^ 4 * hnn
  have q3 : 2 * x.n * ((A * x.s) ^ 2 * (A ^ 4 * x.s ^ 4)) = 2 * A ^ 6 * x.s ^ 4 := by linear_combination 2 * A ^ 6 * x.s ^ 4 * hnn
  rw [q4] at tx4 ty4; rw [q6] at tx6 ty6; rw [q3] at kx ky
  norm_num only at tx4 ty4 tx6 ty6
  have p1 : 0 ≤ A ^ 6 * x.s ^ 2 := by positivity
  have p2 : 0 ≤ A ^ 4 * x.s ^ 4 := by positivity
  have p3 : 0 ≤ A ^ 6 * x.s ^ 4 := by positivity
  have p4 : 0 ≤ A ^ 4 * x.s ^ 2 := by positivity
  obtain ⟨a1, a2⟩ := abs_le.1 tx4; obtain ⟨b1, b2⟩ := abs_le.1 ty4
  obtain ⟨c1, c2⟩ := abs_le.1 tx6; obtain ⟨d1, d2⟩ := abs_le.1 ty6
  obtain ⟨e1, e2⟩ := abs_le.1 kx; obtain ⟨f1, f2⟩ := abs_le.1 ky
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem value (A : ℝ) : ∃ c N2 : ℝ, 0 ≤ c ∧ ∀ (x : Ctx) (T' : Matrix (Fin x.n) (Fin x.n) ℝ), Ok A x → Ok A (tab x T') → x.K = Kn A x.n → N2 ≤ x.n →
    |pf x.T - pf T' * (1 + e1 x (tab x T'))| ≤ c * (x.s ^ 5 + x.s ^ 2 * |tS x 4 - tS (tab x T') 4|) := by
  obtain ⟨c1, N1, c10, h1⟩ := compare A
  obtain ⟨b, N3, b1, h2⟩ := Fb A
  obtain ⟨c3, c30, h3⟩ := om_sum
  obtain ⟨c4, c40, h4⟩ := parts A
  by_cases hC : 1 ≤ CC A
  swap
  · exact ⟨0, 0, le_rfl, fun x T' hx _ _ _ => absurd hx.C1 hC⟩
  obtain ⟨c5, c50, h5⟩ := tailsum A hC
  have b0 : 0 ≤ b := by linarith
  refine ⟨c1 + 2 * (c3 * (b * (32 + 4096 * c4))) + 2 * (c4 * (6 * (b * (4096 * c5)))) + 2 * ((1 + c4) * (c3 * b)) + c5 + c5 * (1 + 2 * c4), max (max N1 N3) (512 * CC A ^ 3 * 6),
    by positivity, fun x T' hx hy hK hn => ?_⟩
  have hs := hx.s0; have hs1 := hx.s1; have hn0 := hx.n0
  have g1 := h1 x T' hx hy ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨nF', -⟩ := h2 (tab x T') hy ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  change x.N (tab x T').F ≤ b at nF'
  have K6 : 6 ≤ x.K := by
    rw [hK, Kn]; refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]; push_cast
    have := (le_max_right _ _).trans hn; linarith
  obtain ⟨tx, q⟩ := h5 x hx hK
  obtain ⟨ty, -⟩ := h5 (tab x T') hy hK
  change |pf T' - ∑ k ∈ range (x.K + 1), om x.n k * PowerSeries.coeff k (tab x T').F| ≤ c5 * x.s ^ 5 at ty
  obtain ⟨p4, p6⟩ := h4 x T' hx hy
  set y := tab x T' with hyd
  set F' : PowerSeries ℝ := y.F with hF'
  set u := tS x 4 - tS y 4 with hu
  set a4 := u / 8 with ha4
  set a6 := (tS x 6 - tS y 6) / 12 - (K3 x - K3 y) / 3 with ha6
  have he : e1 x y = a4 + a6 := rfl
  have hE : E1 x y = mo a4 4 + mo a6 6 := rfl
  set m := x.s ^ 5 + x.s ^ 2 * |u| with hm
  have eu := abs_nonneg u
  have m0 : 0 ≤ m := by positivity
  have s5m : x.s ^ 5 ≤ m := by rw [hm]; have : 0 ≤ x.s ^ 2 * |u| := by positivity
                               linarith
  have s2um : x.s ^ 2 * |u| ≤ m := by rw [hm]; have : 0 ≤ x.s ^ 5 := by positivity
                                      linarith
  have s6 : x.s ^ 2 * x.s ^ 4 ≤ m := by
    refine le_trans ?_ s5m; rw [← pow_add]; exact pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have a4u : |a4| ≤ |u| := by rw [ha4, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have s21 : x.s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have s41 : x.s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
  have a41 : |a4| ≤ c4 := p4.trans (mul_le_of_le_one_right c40 s21)
  have a61 : |a6| ≤ c4 := p6.trans (mul_le_of_le_one_right c40 s41)
  -- sums with om
  set S : PowerSeries ℝ → ℝ := fun f => ∑ k ∈ range (x.K + 1), om x.n k * PowerSeries.coeff k f with hS
  have Sadd : ∀ f g, S (f + g) = S f + S g := fun f g => by
    simp only [hS, map_add, mul_add, sum_add_distrib]
  have S1 : |S (x.F - F' * (1 + E1 x y))| ≤ c1 * m := ((h3 A x hx _).2).trans g1
  have s2E : x.s ^ 2 * x.N (F' * E1 x y) ≤ 2 * (b * (32 + 4096 * c4)) * m := by
    have n1 : x.N (E1 x y) ≤ 32 * |u| + 4096 * (c4 * x.s ^ 4) := by
      rw [hE]
      refine (N_add x _ _).trans ((add_le_add (N_mo x _ _) (N_mo x _ _)).trans ?_)
      rw [ha4, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have n2 := N_mul_le x nF' n1
    calc _ ≤ x.s ^ 2 * (b * (32 * |u| + 4096 * (c4 * x.s ^ 4))) := by gcongr
      _ = b * (32 * (x.s ^ 2 * |u|) + 4096 * c4 * (x.s ^ 2 * x.s ^ 4)) := by ring
      _ ≤ b * (32 * m + 4096 * c4 * m) := by gcongr
      _ = 1 * (b * (32 + 4096 * c4)) * m := by ring
      _ ≤ _ := by gcongr; norm_num
  have S2 : |S (F' * E1 x y) - DiagonalSecond.tv x (F' * E1 x y)| ≤ 2 * (c3 * (b * (32 + 4096 * c4))) * m := by
    refine ((h3 A x hx _).1).trans ?_
    calc _ = c3 * (x.s ^ 2 * x.N (F' * E1 x y)) := by ring
      _ ≤ c3 * (2 * (b * (32 + 4096 * c4)) * m) := by gcongr
      _ = _ := by ring
  have sh : ∀ (a : ℝ) (r : ℕ), r ≤ 6 → |a| ≤ c4 → |DiagonalSecond.tv x (F' * mo a r) - a * DiagonalSecond.tv x F'| ≤ c4 * (6 * (b * (4096 * c5))) * m := fun a r hr ha => by
    refine (tv_shift F' a r (by omega)).trans ?_
    have t1 : (1 / 4 : ℝ) ^ (x.K + 1 - r) ≤ 4096 * (c5 * x.s ^ 5) := by
      have e : (1 / 4 : ℝ) ^ (x.K + 1 - r) = 4 ^ r * (1 / 4) ^ (x.K + 1) := by
        have : (1 / 4 : ℝ) ^ (x.K + 1) = (1 / 4) ^ r * (1 / 4) ^ (x.K + 1 - r) := by rw [← pow_add]; congr 1; omega
        rw [this, ← mul_assoc, ← mul_pow]; norm_num
      rw [e]
      have h46 : (4 : ℝ) ^ r ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) hr
      exact mul_le_mul (h46.trans (by norm_num)) q (by positivity) (by norm_num)
    have r6 : (r : ℝ) ≤ 6 := by exact_mod_cast hr
    have nF0 := N0 x F'
    calc _ ≤ c4 * (6 * (b * (4096 * (c5 * x.s ^ 5)))) := by gcongr
      _ = c4 * (6 * (b * (4096 * c5))) * x.s ^ 5 := by ring
      _ ≤ _ := by gcongr
  have tvadd : DiagonalSecond.tv x (F' * E1 x y) = DiagonalSecond.tv x (F' * mo a4 4) + DiagonalSecond.tv x (F' * mo a6 6) := by
    rw [hE, mul_add]; simp only [DiagonalSecond.tv, map_add, sum_add_distrib]
  have S3 := sh a4 4 (by norm_num) a41
  have S4 := sh a6 6 le_rfl a61
  have S5 : |(a4 + a6) * (DiagonalSecond.tv x F' - S F')| ≤ 2 * ((1 + c4) * (c3 * b)) * m := by
    have t := (h3 A x hx F').1
    rw [abs_sub_comm] at t
    rw [abs_mul]
    have t2 : |a4 + a6| ≤ |u| + c4 * x.s ^ 4 := (abs_add_le _ _).trans (add_le_add a4u p6)
    calc _ ≤ (|u| + c4 * x.s ^ 4) * (c3 * x.s ^ 2 * b) := mul_le_mul t2 (t.trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = (x.s ^ 2 * |u| + c4 * (x.s ^ 2 * x.s ^ 4)) * (c3 * b) := by ring
      _ ≤ (m + c4 * m) * (c3 * b) := by gcongr
      _ = 1 * ((1 + c4) * (c3 * b)) * m := by ring
      _ ≤ _ := by gcongr; norm_num
  have S6 : |(pf T' - S F') * (1 + (a4 + a6))| ≤ c5 * (1 + 2 * c4) * m := by
    rw [abs_mul]
    have t2 : |1 + (a4 + a6)| ≤ 1 + 2 * c4 := by
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le a4 a6
      rw [abs_one]; linarith
    calc _ ≤ c5 * x.s ^ 5 * (1 + 2 * c4) := mul_le_mul ty t2 (abs_nonneg _) (by positivity)
      _ ≤ c5 * m * (1 + 2 * c4) := by gcongr
      _ = _ := by ring
  have S7 : |pf x.T - S x.F| ≤ c5 * m := tx.trans (by gcongr)
  have e : pf x.T - pf T' * (1 + e1 x y) = S (x.F - F' * (1 + E1 x y)) + (S (F' * E1 x y) - DiagonalSecond.tv x (F' * E1 x y)) +
      (DiagonalSecond.tv x (F' * mo a4 4) - a4 * DiagonalSecond.tv x F') + (DiagonalSecond.tv x (F' * mo a6 6) - a6 * DiagonalSecond.tv x F') +
      (a4 + a6) * (DiagonalSecond.tv x F' - S F') + (pf x.T - S x.F) - (pf T' - S F') * (1 + (a4 + a6)) := by
    have s1 : S x.F = S (x.F - F' * (1 + E1 x y)) + (S F' + S (F' * E1 x y)) := by
      rw [← Sadd, ← Sadd]; congr 1; ring
    rw [he, tvadd]
    linear_combination s1
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add S1 S2)) S3)) S4)) S5)) S7)) S6).trans (le_of_eq (by ring)))

end DiagonalSecond
