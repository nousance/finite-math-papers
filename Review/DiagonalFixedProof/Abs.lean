module

public import Review.DiagonalLogProof.Deficiency
public import Review.MarginMatchProof.Answer

@[expose] public section

/-! # The normalized count of diagonals is close to its mean, even on rare events -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFixed
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog
open MarginMatch (av)
open MarginPairs (ind)
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

theorem pr_same (E : (Fin m → Fin n → Bool) → Prop) : MarginLowRank.Answer.pr m n d e E = pr m n d e E := rfl

theorem av_def (f : (Fin m → Fin n → Bool) → ℝ) :
    av m n d e f = (∑ X : Fin m → Fin n → Bool with Regular d e X, f X) / #{X : Fin m → Fin n → Bool | Regular d e X} := rfl

theorem av_mean {G : (Fin m → Fin n → Bool) → Prop} (g0 : (0 : ℝ) < #(fam m n d e G)) (f : (Fin m → Fin n → Bool) → ℝ) :
    av m n d e (fun X => f X * ind (G X)) = pr m n d e G * mean m n d e G f := by
  rw [av_def, mean_eq, pr_eq]
  have : ∑ X : Fin m → Fin n → Bool with Regular d e X, f X * ind (G X) = ∑ X ∈ fam m n d e G, f X := by
    simp only [ind, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext X; rw [mem_fam, mem_filter]; simp
  rw [this]; field_simp

/-- The mean of R. -/
def mu (m n d e : ℕ) : ℝ := mean m n d e (fun _ => True) (R d)

/-- The relative deviation of R. -/
def dev (e : ℕ) (H : Fin m → Fin n → Bool) (d : ℕ) : ℝ := R d H / mu m n d e - 1

theorem mean_mono {F : (Fin m → Fin n → Bool) → Prop} {X Z : (Fin m → Fin n → Bool) → ℝ}
    (h : ∀ H, Regular d e H → X H ≤ Z H) : mean m n d e F X ≤ mean m n d e F Z := by
  rw [mean_eq, mean_eq]
  gcongr with H hH
  exact h H (mem_fam.mp hH).1

/-- The fourth moment on events of probability at least exp(-K n). -/
theorem fourth_abs {η K : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) (hK : 0 ≤ K) : ∃ B : ℝ, 0 < B ∧ ∀ (m n d e : ℕ), 2 ≤ m → m ≤ n →
    η ≤ density n d → ∀ (F : (Fin m → Fin n → Bool) → Prop) (L : ℝ), pr m n d e F = Real.exp (-L) → L ≤ K * n →
      mean m n d e F (fun H => |tau d H 2 - Y₀ m n d / (density n d * n) ^ 4|) ≤ B / (n * Real.sqrt n) := by
  obtain ⟨C, C0, h⟩ := FiniteMath.Verification.DiagonalFourth.fourth_moment hw
  refine ⟨(1 / η) ^ 4 * (C * (1 + K) ^ 2), by positivity, ?_⟩
  intro m n d e hm hmn h1 F L hL hLK
  have hn : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have d0 : 0 < density n d := by linarith
  obtain ⟨f0, -, L0⟩ := fam_pos hL
  have h' : mean m n d e F (fun H => |Y d H - Y₀ m n d|) ≤ C * (m * n * Real.sqrt (1 + L) + L * (n + L)) := h m n d e hm hmn F L hL
  have e1 : mean m n d e F (fun H => |tau d H 2 - Y₀ m n d / (density n d * n) ^ 4|) =
      1 / (density n d * n) ^ 4 * mean m n d e F (fun H => |Y d H - Y₀ m n d|) := by
    have b := mean_lin f0 (fun H => |Y d H - Y₀ m n d|) (fun H => 0) (1 / (density n d * n) ^ 4) 0 0
    simp only [mul_zero, add_zero] at b
    rw [zero_mul, add_zero] at b
    rw [← b]; congr 1; funext H
    rw [tau_four, ← sub_div, abs_div, abs_of_pos (show 0 < (density n d * n) ^ 4 by positivity)]; ring
  have s1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact n1
  have s2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
  have sL : Real.sqrt (1 + L) ≤ (1 + K) * Real.sqrt n := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, sq (Real.sqrt n), s2]
    nlinarith [mul_nonneg hK n0.le, mul_nonneg (mul_nonneg hK hK) n0.le]
  have dn : 1 / (density n d * n) ≤ 1 / η / n := by
    rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have d4 : 1 / (density n d * n) ^ 4 ≤ (1 / η / n) ^ 4 := by rw [← one_div_pow]; gcongr
  have k : (m : ℝ) * n * Real.sqrt (1 + L) + L * (n + L) ≤ (1 + K) ^ 2 * (n ^ 2 * Real.sqrt n) := by
    have k1 : (m : ℝ) * n * Real.sqrt (1 + L) ≤ (1 + K) * (n ^ 2 * Real.sqrt n) := by
      calc _ ≤ (n : ℝ) * n * ((1 + K) * Real.sqrt n) := by gcongr
        _ = _ := by ring
    have k2 : L * (n + L) ≤ K * (1 + K) * (n ^ 2 * Real.sqrt n) := by
      calc _ ≤ (K * n) * (n + K * n) := by gcongr
        _ = K * (1 + K) * (n ^ 2 * 1) := by ring
        _ ≤ _ := by gcongr
    linarith
  rw [e1]
  calc _ ≤ (1 / η / n) ^ 4 * (C * ((1 + K) ^ 2 * (n ^ 2 * Real.sqrt n))) := by
        exact mul_le_mul d4 (h'.trans (by gcongr)) (le_mean f0 fun _ _ _ => abs_nonneg _) (by positivity)
    _ = (1 / η) ^ 4 * (C * (1 + K) ^ 2) * (Real.sqrt n / n ^ 2) := by field_simp
    _ = _ := by
        rw [div_eq_mul_one_div ((1 / η) ^ 4 * (C * (1 + K) ^ 2))]
        congr 1
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc _ = n * (Real.sqrt n * Real.sqrt n) := by ring
          _ = _ := by rw [s2]; ring

/-- The part of an event of small probability is small even with the crude bound. -/
theorem abs_small {η K : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) (hK : 0 ≤ K) : ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ (m n d e : ℕ), N ≤ n → 1 ≤ m → m ≤ n → η ≤ density n d → density n d ≤ 1 - η → ∀ G : (Fin m → Fin n → Bool) → Prop,
      av m n d e (fun X => |dev e X d| * ind (G X)) ≤ C / (n * Real.sqrt n) * (pr m n d e G + Real.exp (-(K * n))) := by
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  set K' := K + A + 1 with hK'
  have K'0 : 0 < K' := by positivity
  obtain ⟨κ, Ca, κ0, κ1, Ca0, ha⟩ := averages hη
  obtain ⟨B, B0, hB⟩ := fourth_abs (K := K') hη hw K'0.le
  obtain ⟨Cb, c, Cb0, c0, hb⟩ := base hη hw
  set X0 := A + A * (2 + 4 * A) with hX0
  set P := (Ca * (1 + K' ^ 3) + B + Cb + B) / c with hP
  set Q := (Real.exp X0 / c + 1) * 6 with hQ
  have P0 : 0 < P := by positivity
  have Q0 : 0 < Q := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (K' / κ)
  refine ⟨P + Q, max N 1, by positivity, ?_⟩
  intro m n d e hNn hm hmn h1 h2 G
  have hn := hm.trans hmn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr n0
  have s2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
  have sn : Real.sqrt n ≤ n := by nlinarith [show 1 ≤ Real.sqrt n by rw [Real.one_le_sqrt]; exact n1]
  set r := (n : ℝ) * Real.sqrt n with hr
  have r0 : 0 < r := by positivity
  have r2 : r ≤ n ^ 2 := by rw [hr, sq]; gcongr
  have r3 : r ≤ n ^ 3 := r2.trans (pow_le_pow_right₀ n1 (by norm_num))
  have prn : 0 ≤ pr m n d e G := by unfold pr; positivity
  by_cases hex : ∃ H : Fin m → Fin n → Bool, Regular d e H
  swap
  · have : av m n d e (fun X => |dev e X d| * ind (G X)) = 0 := by
      rw [av_def, sum_eq_zero, zero_div]
      intro X hX; exact absurd ⟨X, (mem_filter.mp hX).2⟩ hex
    rw [this]; positivity
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := hb m n d e hm hmn h1 h2 hex
  have hm2 : 2 ≤ m := by obtain ⟨H0, hH0⟩ := hex; exact two_rows hη hm hn h1 h2 H0 hH0
  set b := Real.exp (-bb m n d) with hbdef
  have bp : 0 < b := Real.exp_pos _
  set q := b * mean m n d e (fun _ => True) (R d) with hq
  have q0 : 0 < q := lt_of_lt_of_le c0 b1
  have mu0 : 0 < mu m n d e := (mul_pos_iff_of_pos_left bp).mp q0
  have dv0 : ∀ X : Fin m → Fin n → Bool, dev e X d = (b * R d X - q) / q := by
    intro X
    have e1 : q = b * mu m n d e := rfl
    rw [dev, e1]; field_simp
  rcases le_or_gt (Real.exp (-(K' * n))) (pr m n d e G) with big | small
  · have pG : 0 < pr m n d e G := lt_of_lt_of_le (Real.exp_pos _) big
    obtain ⟨L, hL⟩ : ∃ L, L = -Real.log (pr m n d e G) := ⟨_, rfl⟩
    have hL' : pr m n d e G = Real.exp (-L) := by rw [hL, neg_neg, Real.exp_log pG]
    have LK : L ≤ K' * n := by
      have := Real.log_le_log (Real.exp_pos _) big
      rw [Real.log_exp] at this; linarith
    obtain ⟨g0, -, L0⟩ := fam_pos hL'
    have Lκ : L ≤ κ * n ^ 2 := by
      have : K' / κ ≤ n := hN.trans (by exact_mod_cast (le_max_left _ _).trans hNn)
      rw [div_le_iff₀ κ0] at this
      calc L ≤ K' * n := LK
        _ ≤ (n * κ) * n := by gcongr
        _ = _ := by ring
    obtain ⟨a1, -⟩ := ha m n d e hm hmn h1 h2 G L hL' Lκ
    have a2 := hB m n d e hm2 hmn h1 G L hL' LK
    have a3 := hB m n d e hm2 hmn h1 (fun _ => True) 0 (pr_true hex) (by positivity)
    obtain ⟨t0, -, -⟩ := fam_pos (pr_true hex)
    set y := Y₀ m n d / (density n d * n) ^ 4 with hy
    have a4 : |mean m n d e (fun _ => True) (fun H => tau d H 2) - y| ≤ B / r := by
      refine le_trans ?_ a3
      refine le_trans (le_of_eq ?_) (mean_abs _)
      have := mean_lin t0 (fun H => tau d H 2) (fun _ => 0) 1 0 (-y)
      simp only [mul_zero, add_zero, one_mul, ← sub_eq_add_neg] at this
      rw [zero_mul, add_zero] at this
      rw [this]
    have a1' : mean m n d e G (fun H => |dv d H|) ≤ Ca * (1 + K' ^ 3) / r := by
      refine a1.trans ?_
      rw [mul_div_assoc]; gcongr
      have z1 : (m : ℝ) / n ^ 3 ≤ 1 / r := by
        rw [div_le_div_iff₀ (by positivity) r0, one_mul]
        calc (m : ℝ) * r ≤ n * n ^ 2 := by gcongr
          _ = _ := by ring
      have z2 : L ^ 3 / (n : ℝ) ^ 6 ≤ K' ^ 3 / r := by
        rw [div_le_div_iff₀ (by positivity) r0]
        calc L ^ 3 * r ≤ (K' * n) ^ 3 * n ^ 3 := by gcongr
          _ = _ := by ring
      rw [add_div]; linarith
    have b2' : |q - 1 - y / 4| ≤ (Cb + B) / r := by
      have e1 : q - 1 - y / 4 = (q - 1 - mean m n d e (fun _ => True) (fun H => tau d H 2) / 4) +
        (mean m n d e (fun _ => True) (fun H => tau d H 2) - y) / 4 := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), add_div]
      refine add_le_add (b2.trans ?_) ?_
      · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) r0]
        calc Cb * m * r ≤ Cb * n * n ^ 2 := by gcongr
          _ = _ := by ring
      · have : 0 ≤ B / r := by positivity
        linarith
    have point : ∀ H : Fin m → Fin n → Bool, Regular d e H →
        |dev e H d| ≤ 1 / c * |dv d H| + 1 / c * |tau d H 2 - y| + (Cb + B) / r / c := by
      intro H _
      rw [dv0, abs_div, abs_of_pos q0]
      have e1 : b * R d H - q = dv d H + (tau d H 2 - y) / 4 - (q - 1 - y / 4) := by rw [dv]; ring
      have e2 : |b * R d H - q| ≤ |dv d H| + |tau d H 2 - y| + (Cb + B) / r := by
        rw [e1]
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) b2')
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [abs_nonneg (tau d H 2 - y)]
      calc _ ≤ (|dv d H| + |tau d H 2 - y| + (Cb + B) / r) / c := by gcongr
        _ = _ := by ring
    have mm := (mean_mono (F := G) point).trans (le_of_eq (mean_lin g0 _ _ _ _ _))
    have mb : mean m n d e G (fun H => |dev e H d|) ≤ P / r := by
      refine mm.trans ?_
      calc _ ≤ 1 / c * (Ca * (1 + K' ^ 3) / r) + 1 / c * (B / r) + (Cb + B) / r / c := by gcongr
        _ = _ := by rw [hP]; field_simp; ring
    rw [av_mean g0 (fun H => |dev e H d|)]
    calc _ ≤ pr m n d e G * (P / r) := by gcongr
      _ = P / r * pr m n d e G := by ring
      _ ≤ (P + Q) / r * (pr m n d e G + Real.exp (-(K * n))) := by
          gcongr
          · linarith
          · linarith [Real.exp_pos (-(K * n))]
  · have A1 : 1 ≤ A := by rw [hA, le_div_iff₀ hη]; linarith
    have An1 : 1 ≤ A ^ n := one_le_pow₀ A1
    have An : A ^ n ≤ Real.exp (A * n) := by
      calc A ^ n ≤ Real.exp A ^ n := by gcongr; have := Real.add_one_le_exp A; linarith
        _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
    have pt : ∀ H : Fin m → Fin n → Bool, Regular d e H → |dev e H d| * ind (G H) ≤ (Real.exp X0 / c + 1) * A ^ n * ind (G H) := by
      intro H _
      have := MarginPairs.ind_nonneg (G H)
      gcongr
      have R1 := R_le hη hmn h1 (by linarith) H
      have R0 : 0 ≤ R d H := by
        have : 0 ≤ density n d := by linarith
        rw [R]; positivity
      have hbb := bb_abs (m := m) hη hn hmn h1 h2
      have e1 : b ≤ Real.exp X0 := Real.exp_le_exp.mpr ((neg_le_abs _).trans hbb)
      have e2 : dev e H d = b * R d H / q - 1 := by rw [dv0]; field_simp
      have e3 : b * R d H / q ≤ Real.exp X0 / c * A ^ n := by
        calc _ ≤ Real.exp X0 * A ^ n / c := by gcongr
          _ = _ := by ring
      have e4 : 0 ≤ b * R d H / q := by positivity
      have e5 : 0 ≤ Real.exp X0 / c * A ^ n := by positivity
      rw [e2, add_mul, one_mul, abs_le]; constructor <;> linarith
    refine (MarginMatch.av_mono pt).trans ?_
    rw [MarginMatch.av_mul, ← MarginMatch.pr_av]
    have E : A ^ n * pr m n d e G ≤ 6 / r * Real.exp (-(K * n)) := by
      calc _ ≤ Real.exp (A * n) * Real.exp (-(K' * n)) := by gcongr
        _ = Real.exp (-n) * Real.exp (-(K * n)) := by rw [← Real.exp_add, ← Real.exp_add, hK']; congr 1; ring
        _ ≤ 6 / n ^ 3 * Real.exp (-(K * n)) := by gcongr; exact exp_cube n0
        _ ≤ _ := by gcongr
    calc _ = (Real.exp X0 / c + 1) * (A ^ n * pr m n d e G) := by rw [pr_same]; ring
      _ ≤ (Real.exp X0 / c + 1) * (6 / r * Real.exp (-(K * n))) := by gcongr
      _ = Q / r * Real.exp (-(K * n)) := by rw [hQ]; ring
      _ ≤ _ := by
          gcongr
          · linarith
          · linarith

end DiagonalFixed
