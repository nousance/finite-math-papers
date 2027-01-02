module

public import Review.DiagonalWideRareProof.Size
public import Review.DiagonalResponse.Solution

@[expose] public section

/-! # The change of the probability of the event -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRare
open Finset Filter Topology
open FiniteMath.Verification
open FiniteMath.Verification.DiagonalResponse (pr mean M Δ v density Regular HansonWrightStatement Invariant)
open FiniteMath.Verification.DiagonalChiSquare (Y Y₀ γ)
open scoped Classical

/-- The event: the statistic lies in [u, 2u]. -/
def Ev (m l n : ℕ) (H : Fin m → Fin n → Bool) : Prop := uu m l ≤ st m n (n / 2) H ∧ st m n (n / 2) H ≤ 2 * uu m l

def P (m l n : ℕ) : ℝ := pr m n (n / 2) (m / 2) (Ev m l n)

/-- n is chosen large enough. -/
def Cho (m l n : ℕ) : Prop := m.choose (m / 2) ∣ n ∧ m ^ 6 ≤ n ∧ 1 / 2 * lp m l ≤ P m l n ∧ P m l n ≤ 2 * lp m l

theorem P_mean (m l n : ℕ) : P m l n =
    DiagonalChiSquare.mean m n (n / 2) (m / 2) (fun _ => True) fun H => ind (Set.Icc (uu m l) (2 * uu m l)) (st m n (n / 2) H) := by
  unfold P pr DiagonalChiSquare.mean
  simp only [and_true]
  refine congrArg₂ (· / ·) ?_ rfl
  have e2 := Finset.sum_boole (R := ℝ) (fun H : Fin m → Fin n → Bool => Ev m l n H) (univ.filter fun H : Fin m → Fin n → Bool => Regular (n / 2) (m / 2) H)
  rw [filter_filter] at e2
  refine Eq.trans e2.symm (sum_congr rfl fun H _ => ?_)
  unfold ind
  by_cases c : Ev m l n H
  · rw [if_pos c, if_pos (show st m n (n / 2) H ∈ Set.Icc (uu m l) (2 * uu m l) from c)]
  · rw [if_neg c, if_neg (show ¬ st m n (n / 2) H ∈ Set.Icc (uu m l) (2 * uu m l) from c)]

theorem P_limit {m l : ℕ} (hm : Even m) (h4 : 4 ≤ m) :
    Tendsto (fun k : ℕ => P m l (m.choose (m / 2) * k)) atTop (𝓝 (lp m l)) := by
  simp only [P_mean]; exact interval hm h4 _ _

theorem chosen {m l : ℕ} (hm : Even m) (h2 : 200 ≤ m) (hl : m ≤ l) : ∀ᶠ k : ℕ in atTop, Cho m l (m.choose (m / 2) * k) := by
  have p0 : 0 < lp m l := (Real.exp_pos _).trans_le (lp_lower h2 hl)
  have t := P_limit (l := l) hm (by omega)
  filter_upwards [t.eventually (lt_mem_nhds (show 1 / 2 * lp m l < lp m l by linarith)),
    t.eventually (gt_mem_nhds (show lp m l < 2 * lp m l by linarith)), eventually_ge_atTop (m ^ 6)] with k a b c
  refine ⟨dvd_mul_right _ _, c.trans (Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.div_le_self _ _))), a.le, b.le⟩

/-- L = -log pr(F) is of order l. -/
theorem rarity {m l n : ℕ} (h2 : 200 ≤ m) (hl : m ≤ l) (h : Cho m l n) :
    0 < P m l n ∧ 1 / 8 * (l : ℝ) ≤ -Real.log (P m l n) ∧ -Real.log (P m l n) ≤ 26 * l := by
  obtain ⟨-, -, a, b⟩ := h
  have lo := lp_lower h2 hl
  have up := lp_upper (m := m) (l := l) (by omega) (by omega)
  have p0 : 0 < lp m l := (Real.exp_pos _).trans_le lo
  have q0 : 0 < P m l n := by linarith
  have l2 : (200 : ℝ) ≤ l := by exact_mod_cast h2.trans hl
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  refine ⟨q0, ?_, ?_⟩
  · rw [le_neg, Real.log_le_iff_le_exp q0]
    calc _ ≤ Real.exp 1 * Real.exp (-(l / 4)) := b.trans (mul_le_mul e1 up p0.le (Real.exp_pos _).le)
      _ = Real.exp (1 + -(l / 4)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [neg_le, Real.le_log_iff_exp_le q0]
    have q : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    calc Real.exp (-(26 * l)) ≤ Real.exp (-1 + -(25 * l)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-1) * Real.exp (-(25 * l)) := Real.exp_add _ _
      _ ≤ 1 / 2 * lp m l := mul_le_mul q lo (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := a

theorem Y_perm {m n d : ℕ} (H : Fin m → Fin n → Bool) (τ : Equiv.Perm (Fin n)) : Y d (fun i j => H i (τ j)) = Y d H := by
  unfold Y
  congr 2
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, DiagonalChiSquare.W, Matrix.of_apply]
  exact Equiv.sum_comp τ fun l => ((if H i l then (1 : ℝ) else 0) - DiagonalChiSquare.density n d) * ((if H j l then 1 else 0) - DiagonalChiSquare.density n d)

theorem invariant (m l n : ℕ) : Invariant (Ev m l n) := fun τ H h => by
  unfold Ev st at *; rwa [Y_perm]

theorem den {n : ℕ} (hn : 1 ≤ n) (he : Even n) : density n (n / 2) = 1 / 2 := by
  have n0 : (n : ℝ) ≠ 0 := by have : (0 : ℝ) < n := by exact_mod_cast hn
                              exact this.ne'
  unfold density; rw [Nat.cast_div he.two_dvd (by norm_num)]; field_simp; norm_num

/-- M(F) - 1 through the conditional mean of Y - Y₀, at density one half. -/
theorem through (hw : HansonWrightStatement) : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (m n : ℕ), 2 ≤ m → m ≤ n → Even n →
    ∀ (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop), Invariant F → 0 < pr m n (n / 2) (m / 2) F →
      -Real.log (pr m n (n / 2) (m / 2) F) ≤ κ * n ^ 2 →
      |M (n / 2) (m / 2) π F - 1 - 4 / n ^ 4 * mean m n (n / 2) (m / 2) F fun H => Y (n / 2) H - Y₀ m n (n / 2)| ≤
        C * (m / n ^ 3 + (-Real.log (pr m n (n / 2) (m / 2) F)) ^ 3 / n ^ 6) := by
  obtain ⟨κ, C, κ0, C0, h⟩ := DiagonalResponse.signed hw (1 / 2) (by norm_num)
  refine ⟨κ, C + 6, κ0, by linarith, fun m n hm hmn he π F hF p0 hL => ?_⟩
  have hn : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have dd := den hn he
  have d1 : (1 : ℝ) / 2 ≤ density n (n / 2) := dd.ge
  have d2 : density n (n / 2) ≤ 1 - 1 / 2 := by rw [dd]; norm_num
  set L := -Real.log (pr m n (n / 2) (m / 2) F) with hLd
  have eL : pr m n (n / 2) (m / 2) F = Real.exp (-L) := by rw [hLd, neg_neg, Real.exp_log p0]
  have s := h m n (n / 2) (m / 2) (by omega) hmn d1 d2 π F hF L eL hL
  have f0 : (0 : ℝ) < #(DiagonalLog.fam m n (n / 2) (m / 2) F) := (DiagonalLog.fam_pos eL).1
  have y := DiagonalLog.y0 (η := 1 / 2) (by norm_num) hm hn hmn d1 d2
  change |Y₀ m n (n / 2) / (density n (n / 2) * n) ^ 4 - v m n (n / 2) ^ 2 / (m - 1) - v m n (n / 2) ^ 2 / n| ≤ _ at y
  rw [dd] at y
  have L0 : 0 ≤ L := by
    have : pr m n (n / 2) (m / 2) F ≤ 1 := by
      unfold pr
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      refine Nat.cast_le.2 (card_le_card fun H hH => ?_)
      rw [mem_filter] at hH ⊢; exact ⟨hH.1, hH.2.1⟩
    rw [hLd]; linarith [Real.log_nonpos p0.le this]
  have eΔ : mean m n (n / 2) (m / 2) F (Δ (n / 2)) = (1 / 2 * n : ℝ)⁻¹ ^ 4 * mean m n (n / 2) (m / 2) F (Y (n / 2)) + -(v m n (n / 2) ^ 2 / (m - 1)) := by
    have l := DiagonalLog.mean_lin f0 (Y (n / 2)) (fun _ => 0) ((1 / 2 * n : ℝ)⁻¹ ^ 4) 0 (-(v m n (n / 2) ^ 2 / (m - 1)))
    simp only [zero_mul, add_zero] at l
    refine Eq.trans ?_ l
    unfold mean DiagonalIdentities.mean
    congr 1
    refine sum_congr rfl fun H _ => ?_
    have t4 : DiagonalResponse.tau (n / 2) H 2 = Y (n / 2) H / (density n (n / 2) * n) ^ 4 := DiagonalIdentities.tau_four H
    rw [Δ, t4, dd]; field_simp; ring
  have eY : mean m n (n / 2) (m / 2) F (fun H => Y (n / 2) H - Y₀ m n (n / 2)) = mean m n (n / 2) (m / 2) F (Y (n / 2)) - Y₀ m n (n / 2) := by
    have l := DiagonalLog.mean_lin f0 (Y (n / 2)) (fun _ => 0) 1 0 (-Y₀ m n (n / 2))
    simp only [zero_mul, add_zero, one_mul] at l
    refine Eq.trans ?_ l
    unfold mean DiagonalIdentities.mean
    congr 1
  rw [eY]; rw [eΔ] at s
  generalize mean m n (n / 2) (m / 2) F (Y (n / 2)) = A at *
  generalize Y₀ m n (n / 2) = B at *
  generalize v m n (n / 2) ^ 2 / ((m : ℝ) - 1) = V1 at *
  generalize v m n (n / 2) ^ 2 / (n : ℝ) = V2 at *
  have key : M (n / 2) (m / 2) π F - 1 - 4 / n ^ 4 * (A - B) =
      (M (n / 2) (m / 2) π F - (1 + 1 / 4 * ((1 / 2 * n : ℝ)⁻¹ ^ 4 * A + -V1 - V2))) + 1 / 4 * (B / (1 / 2 * n) ^ 4 - V1 - V2) := by
    field_simp; ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have p1 : 0 ≤ (m : ℝ) / n ^ 3 := by positivity
  have p2 : 0 ≤ L ^ 3 / n ^ 6 := by positivity
  norm_num at y
  have q : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
  rw [q]
  nlinarith [mul_nonneg C0.le p1, mul_nonneg C0.le p2]

theorem gam_bounds {m : ℕ} (h4 : 4 ≤ m) : 1 ≤ γ m ∧ γ m ≤ 3 := by
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h4
  have : (0 : ℝ) < (m - 1) * (m - 3) := mul_pos (by linarith) (by linarith)
  unfold γ
  constructor
  · rw [le_div_iff₀ this]; nlinarith
  · rw [div_le_iff₀ this]; nlinarith

/-- The conditional mean lies between u / (2 n^3) and 3 u / n^3. -/
theorem main_term {m l n : ℕ} (h4 : 4 ≤ m) (hn : 1 ≤ n) (p0 : 0 < P m l n) :
    1 / 2 * (uu m l / n ^ 3) ≤ 4 / n ^ 4 * mean m n (n / 2) (m / 2) (Ev m l n) (fun H => Y (n / 2) H - Y₀ m n (n / 2)) ∧
    4 / n ^ 4 * mean m n (n / 2) (m / 2) (Ev m l n) (fun H => Y (n / 2) H - Y₀ m n (n / 2)) ≤ 3 * (uu m l / n ^ 3) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨g1, g3⟩ := gam_bounds h4
  have u0 : 0 ≤ uu m l := by unfold uu; positivity
  have f0 : (0 : ℝ) < #(DiagonalLog.fam m n (n / 2) (m / 2) (Ev m l n)) :=
    (DiagonalLog.fam_pos (L := -Real.log (P m l n)) (by rw [neg_neg, Real.exp_log p0]; rfl)).1
  have val : ∀ H, Y (n / 2) H - Y₀ m n (n / 2) = γ m * n / 8 * st m n (n / 2) H := fun H => by
    have : γ m ≠ 0 := by linarith
    unfold st; field_simp
  have lo : γ m * n / 8 * uu m l ≤ mean m n (n / 2) (m / 2) (Ev m l n) (fun H => Y (n / 2) H - Y₀ m n (n / 2)) := by
    refine DiagonalLog.le_mean f0 fun H _ hH => ?_
    rw [val]; exact mul_le_mul_of_nonneg_left hH.1 (by positivity)
  have up : mean m n (n / 2) (m / 2) (Ev m l n) (fun H => Y (n / 2) H - Y₀ m n (n / 2)) ≤ γ m * n / 8 * (2 * uu m l) := by
    refine DiagonalLog.mean_le (by positivity) fun H _ hH => ?_
    rw [val]; exact mul_le_mul_of_nonneg_left hH.2 (by positivity)
  constructor
  · calc 1 / 2 * (uu m l / n ^ 3) ≤ γ m * (1 / 2 * (uu m l / n ^ 3)) := le_mul_of_one_le_left (by positivity) g1
      _ = 4 / n ^ 4 * (γ m * n / 8 * uu m l) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
  · calc _ ≤ 4 / n ^ 4 * (γ m * n / 8 * (2 * uu m l)) := mul_le_mul_of_nonneg_left up (by positivity)
      _ = γ m * (uu m l / n ^ 3) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g3 (by positivity)

/-- M(F) - 1 is of order u / n^3. -/
theorem change (hw : HansonWrightStatement) : ∃ m₀ : ℕ, 200 ≤ m₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (m l n : ℕ), m₀ ≤ m → Even m → m ≤ l → l ≤ m ^ 3 → Cho m l n →
    ∀ π : Fin m ↪ Fin n,
      |M (n / 2) (m / 2) π (Ev m l n) - 1 - 4 / n ^ 4 * mean m n (n / 2) (m / 2) (Ev m l n) fun H => Y (n / 2) H - Y₀ m n (n / 2)| ≤
        C * (m / n ^ 3 + (-Real.log (P m l n)) ^ 3 / n ^ 6) ∧
      1 / 4 * (uu m l / n ^ 3) ≤ M (n / 2) (m / 2) π (Ev m l n) - 1 ∧ M (n / 2) (m / 2) π (Ev m l n) - 1 ≤ 4 * (uu m l / n ^ 3) := by
  obtain ⟨κ, C, κ0, C0, h⟩ := through hw
  obtain ⟨N1, h1⟩ := exists_nat_ge (26 / κ)
  obtain ⟨N2, h2⟩ := exists_nat_ge ((4 * (C * (1 + 26 ^ 3))) ^ 2)
  refine ⟨200 + N1 + N2, by omega, C, C0, fun m l n hm em ml lm ch π => ?_⟩
  have m200 : 200 ≤ m := by omega
  obtain ⟨p0, La, Lb⟩ := rarity m200 ml ch
  obtain ⟨dv, big, -, -⟩ := ch
  have mR : (200 : ℝ) ≤ m := by exact_mod_cast m200
  have m0 : (0 : ℝ) < m := by linarith
  have m1 : (1 : ℝ) ≤ m := by linarith
  have mn : m ≤ n := le_trans (Nat.le_self_pow (by norm_num) m) big
  have bigR : (m : ℝ) ^ 6 ≤ n := by exact_mod_cast big
  have n0 : (0 : ℝ) < n := by linarith [show (m : ℝ) ≤ n by exact_mod_cast mn]
  have lmR : (l : ℝ) ≤ m ^ 3 := by exact_mod_cast lm
  have mlR : (m : ℝ) ≤ l := by exact_mod_cast ml
  have en : Even n := by
    obtain ⟨q, rfl⟩ := em
    rw [show (q + q) / 2 = q by omega, ← two_mul] at dv
    exact (even_iff_two_dvd.2 (Nat.two_dvd_centralBinom_of_one_le (by omega))).trans_dvd dv
  have L0 : 0 ≤ -Real.log (P m l n) := le_trans (by positivity) La
  set L := -Real.log (P m l n) with hL
  have L3 : L ≤ 26 * m ^ 3 := by linarith
  have t := h m n (by omega) mn en π (Ev m l n) (invariant m l n) p0 (by
    have k1 : 26 ≤ κ * m := by
      have : 26 / κ ≤ m := h1.trans (by exact_mod_cast (by omega : N1 ≤ m))
      rwa [div_le_iff₀' κ0] at this
    calc -Real.log (pr m n (n / 2) (m / 2) (Ev m l n)) ≤ 26 * m ^ 3 := L3
      _ ≤ κ * m * m ^ 3 := by gcongr
      _ = κ * m ^ 4 := by ring
      _ ≤ κ * m ^ 12 := by gcongr <;> norm_num [m1]
      _ = κ * (m ^ 6) ^ 2 := by ring
      _ ≤ _ := by gcongr)
  refine ⟨t, ?_⟩
  obtain ⟨a, b⟩ := main_term (by omega) (by omega) p0
  have err : C * (m / n ^ 3 + L ^ 3 / n ^ 6) ≤ 1 / 4 * (uu m l / n ^ 3) := by
    have e1 : L ^ 3 / n ^ 6 ≤ 26 ^ 3 * (m / n ^ 3) := by
      rw [div_le_iff₀ (by positivity)]
      calc L ^ 3 ≤ (26 * (m : ℝ) ^ 3) ^ 3 := by gcongr
        _ = 26 ^ 3 * (m : ℝ) ^ 9 := by ring
        _ ≤ 26 ^ 3 * (m : ℝ) ^ 19 := by gcongr <;> norm_num [m1]
        _ = 26 ^ 3 * m * ((m : ℝ) ^ 6) ^ 3 := by ring
        _ ≤ 26 ^ 3 * m * n ^ 3 := by gcongr
        _ = _ := by field_simp
    have e2 : 4 * (C * (1 + 26 ^ 3)) ≤ √l := by
      refine Real.le_sqrt_of_sq_le (h2.trans (le_trans ?_ mlR))
      exact_mod_cast (by omega : N2 ≤ m)
    calc C * (m / n ^ 3 + L ^ 3 / n ^ 6) ≤ C * (m / n ^ 3 + 26 ^ 3 * (m / n ^ 3)) := by gcongr
      _ = 1 / 4 * (m * (4 * (C * (1 + 26 ^ 3))) / n ^ 3) := by ring
      _ ≤ 1 / 4 * (m * √l / n ^ 3) := by gcongr
      _ ≤ _ := by unfold uu; gcongr; linarith
  have t2 := abs_le.1 (t.trans err)
  have u0 : 0 ≤ uu m l / n ^ 3 := by unfold uu; positivity
  constructor <;> linarith [t2.1, t2.2]

end DiagonalRare
