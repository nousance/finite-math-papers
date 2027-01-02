module

public import Review.DiagonalLogProof.Average

@[expose] public section

/-! # The probability ratio through the fourth moment -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (singularSq HansonWrightStatement)
open scoped Classical Matrix.Norms.L2Operator Nat

variable {m n d e : ℕ}

theorem two_rows {η : ℝ} (hη : 0 < η) (hm : 1 ≤ m) (hn : 1 ≤ n) (h1 : η ≤ density n d) (h2 : density n d ≤ 1 - η)
    (H : Fin m → Fin n → Bool) (h : Regular d e H) : 2 ≤ m := by
  by_contra hc
  have m1 : m = 1 := by omega
  have hd := pos_d hη h1
  have hh := double H h
  rw [m1, one_mul] at hh
  have e1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0] at hh; omega
    · exact h0
  have : n ≤ d := by rw [hh]; exact Nat.le_mul_of_pos_right n e1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 1 ≤ density n d := by rw [density, le_div_iff₀ n0, one_mul]; exact_mod_cast this
  linarith

/-- The value of Y_0. -/
theorem y0 {η : ℝ} (hη : 0 < η) (hm : 2 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n) (h1 : η ≤ density n d) (h2 : density n d ≤ 1 - η) :
    |Y₀ m n d / (density n d * n) ^ 4 - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n| ≤ 2 * ((1 / η) ^ 2 + (1 / η) ^ 3) * (m / n ^ 3) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (0 : ℝ) < m - 1 := by linarith
  have d0 : 0 < density n d := by linarith
  obtain ⟨a0, a1, -⟩ := al_bounds hη h1 h2
  have hA : 1 / density n d ≤ 1 / η := one_div_le_one_div_of_le hη h1
  have A0 : 0 < 1 / η := by positivity
  generalize 1 / η = A at *
  set δ := density n d with hδ
  set s0 := 1 - 2 * (δ * (1 - δ)) with hs0
  have s1 : |s0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg d0.le (show 0 ≤ 1 - δ by linarith), sq_nonneg (1 - 2 * δ)]
  have e : Y₀ m n d / (δ * n) ^ 4 - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n =
      m ^ 2 / ((m - 1) * n ^ 3) * (al n d ^ 2 - al n d * (1 / δ) ^ 2 * s0) := by
    rw [Y₀, v_eq, al]; simp only []; rw [← hδ, hs0]; field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have k1 : (m : ℝ) ^ 2 / ((m - 1) * n ^ 3) ≤ 2 * (m / n ^ 3) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ^ 2 ≤ 2 * m * (m - 1) := by nlinarith
    calc (m : ℝ) ^ 2 * n ^ 3 ≤ 2 * m * (m - 1) * n ^ 3 := by gcongr
      _ = _ := by ring
  have k2 : |al n d ^ 2 - al n d * (1 / δ) ^ 2 * s0| ≤ A ^ 2 + A ^ 3 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]; gcongr
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ A * A ^ 2 * 1 := by gcongr
        _ = _ := by ring
  calc _ ≤ 2 * (m / n ^ 3) * (A ^ 2 + A ^ 3) := by gcongr
    _ = _ := by ring

theorem mean_lin {F : (Fin m → Fin n → Bool) → Prop} (f0 : (0 : ℝ) < #(fam m n d e F)) (X Z : (Fin m → Fin n → Bool) → ℝ) (p q r : ℝ) :
    mean m n d e F (fun H => p * X H + q * Z H + r) = p * mean m n d e F X + q * mean m n d e F Z + r := by
  simp only [mean_eq, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  field_simp

theorem mean_abs {F : (Fin m → Fin n → Bool) → Prop} (X : (Fin m → Fin n → Bool) → ℝ) :
    |mean m n d e F X| ≤ mean m n d e F fun H => |X H| := by
  simp only [mean_eq]
  rw [abs_div, Nat.abs_cast]
  gcongr
  exact abs_sum_le_sum_abs _ _

theorem mean_dv {F : (Fin m → Fin n → Bool) → Prop} (f0 : (0 : ℝ) < #(fam m n d e F)) :
    |Real.exp (-bb m n d) * mean m n d e F (R d) - 1 - mean m n d e F (fun H => tau d H 2) / 4| ≤ mean m n d e F fun H => |dv d H| := by
  refine le_trans (le_of_eq ?_) (mean_abs _)
  congr 1
  have := mean_lin f0 (R d) (fun H => tau d H 2) (Real.exp (-bb m n d)) (-(1 / 4)) (-1)
  rw [show Real.exp (-bb m n d) * mean m n d e F (R d) - 1 - mean m n d e F (fun H => tau d H 2) / 4 =
    Real.exp (-bb m n d) * mean m n d e F (R d) + -(1 / 4) * mean m n d e F (fun H => tau d H 2) + -1 by ring, ← this]
  congr 1; funext H; rw [dv]; ring

/-- The conditional mean of τ_4. -/
theorem mean_tau {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 2 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (F : (Fin m → Fin n → Bool) → Prop) (L : ℝ), pr m n d e F = Real.exp (-L) →
      |mean m n d e F (fun H => tau d H 2) - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n| ≤
        C * (m * Real.sqrt (1 + L) / n ^ 3 + L / n ^ 3 + L ^ 2 / n ^ 4) := by
  obtain ⟨C, C0, h⟩ := FiniteMath.Verification.DiagonalFourth.fourth_moment hw
  refine ⟨C * (1 / η) ^ 4 + 2 * ((1 / η) ^ 2 + (1 / η) ^ 3), by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 F L hL
  have hn : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : 0 < density n d := by linarith
  obtain ⟨f0, -, L0⟩ := fam_pos hL
  have h' : mean m n d e F (fun H => |Y d H - Y₀ m n d|) ≤ C * (m * n * Real.sqrt (1 + L) + L * (n + L)) := h m n d e hm hmn F L hL
  have e1 : mean m n d e F (fun H => tau d H 2) - Y₀ m n d / (density n d * n) ^ 4 =
      1 / (density n d * n) ^ 4 * mean m n d e F (fun H => Y d H - Y₀ m n d) := by
    have a := mean_lin f0 (fun H => Y d H) (fun H => 0) 1 0 (-Y₀ m n d)
    have b := mean_lin f0 (fun H => Y d H) (fun H => 0) (1 / (density n d * n) ^ 4) 0 0
    have c1 : (fun H : Fin m → Fin n → Bool => Y d H - Y₀ m n d) = fun H => 1 * Y d H + 0 * 0 + -Y₀ m n d := by funext H; ring
    have c2 : (fun H : Fin m → Fin n → Bool => tau d H 2) = fun H => 1 / (density n d * n) ^ 4 * Y d H + 0 * 0 + 0 := by
      funext H; rw [tau_four]; ring
    rw [c1, a, c2, b]; ring
  have k1 : |mean m n d e F (fun H => tau d H 2) - Y₀ m n d / (density n d * n) ^ 4| ≤
      C * (1 / η) ^ 4 * (m * Real.sqrt (1 + L) / n ^ 3 + L / n ^ 3 + L ^ 2 / n ^ 4) := by
    rw [e1, abs_mul, abs_of_pos (by positivity)]
    have dn : 1 / (density n d * n) ≤ 1 / η / n := by
      rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have : 1 / (density n d * n) ^ 4 ≤ (1 / η / n) ^ 4 := by
      rw [← one_div_pow]; gcongr
    calc _ ≤ (1 / η / n) ^ 4 * (C * (m * n * Real.sqrt (1 + L) + L * (n + L))) := by
          gcongr; exact (mean_abs _).trans h'
      _ = _ := by field_simp; ring
  have k2 := y0 hη hm hn hmn h1 h2
  have e2 : mean m n d e F (fun H => tau d H 2) - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n =
      (mean m n d e F (fun H => tau d H 2) - Y₀ m n d / (density n d * n) ^ 4) +
      (Y₀ m n d / (density n d * n) ^ 4 - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have s1 : 1 ≤ Real.sqrt (1 + L) := by rw [Real.one_le_sqrt]; linarith
  have k3 : (m : ℝ) / n ^ 3 ≤ m * Real.sqrt (1 + L) / n ^ 3 + L / n ^ 3 + L ^ 2 / n ^ 4 := by
    have a1 : (m : ℝ) / n ^ 3 ≤ m * Real.sqrt (1 + L) / n ^ 3 := by gcongr; exact le_mul_of_one_le_right (by positivity) s1
    have a2 : 0 ≤ L / (n : ℝ) ^ 3 := by positivity
    have a3 : 0 ≤ L ^ 2 / (n : ℝ) ^ 4 := by positivity
    linarith
  rw [add_mul]
  gcongr

theorem pr_true (h : ∃ H : Fin m → Fin n → Bool, Regular d e H) : pr m n d e (fun _ => True) = Real.exp (-0) := by
  obtain ⟨H, hH⟩ := h
  have ee : fam m n d e (fun _ => True) = univ.filter fun H => Regular d e H := by ext H; rw [mem_fam, mem_filter]; simp
  have p : (0 : ℝ) < #(univ.filter fun H : Fin m → Fin n → Bool => Regular d e H) := by
    exact_mod_cast card_pos.mpr ⟨H, mem_filter.mpr ⟨mem_univ _, hH⟩⟩
  rw [pr_eq, ee, neg_zero, Real.exp_zero]
  exact div_self p.ne'

/-- A lower bound for the mean of R that does not depend on n. -/
theorem lower_mean {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n → η ≤ density n d → density n d ≤ 1 - η →
    (∃ H : Fin m → Fin n → Bool, Regular d e H) → c ≤ Real.exp (-bb m n d) * mean m n d e (fun _ => True) (R d) := by
  obtain ⟨c, c0, h⟩ := near_table hη
  set X := 1 / η + 1 / η * (2 + 4 * (1 / η)) with hX
  refine ⟨Real.exp (-X) * (c / Real.sqrt 2), by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 hex
  have hn := hm.trans hmn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨f0, -, -⟩ := fam_pos (pr_true hex)
  have k : c / Real.sqrt 2 ≤ mean m n d e (fun _ => True) (R d) := by
    refine le_mean f0 fun H hH _ => ?_
    obtain ⟨g, b⟩ := h m n d e hn hmn h1 h2 H hH
    refine le_trans ?_ b
    have : 1 - ‖Tp d H‖ ^ 2 + 1 / n ≤ 2 := by
      have : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact n1
      nlinarith [sq_nonneg ‖Tp d H‖]
    have g' := Real.sqrt_pos.mpr g
    gcongr
  have hb := bb_abs (m := m) hη hn hmn h1 h2
  gcongr
  exact (le_abs_self _).trans hb

/-- pr(Z)/δ^m = E R. -/
theorem prob_Z (hn : 1 ≤ n) (hd : 1 ≤ d) (π : Fin m ↪ Fin n) :
    pr m n d e (Prescribed π) / density n d ^ m = mean m n d e (fun _ => True) (R d) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < density n d := by unfold density; have : (0 : ℝ) < d := by exact_mod_cast hd
                                        positivity
  have f0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have a : ∑ H ∈ fam m n d e (fun _ => True), #{τ : Equiv.Perm (Fin n) | Prescribed π fun i j => H i (τ j)} =
      n ! * #(fam m n d e (Prescribed π)) := by
    have := _root_.DiagonalIdentities.average (d := d) (e := e) π (fun _ => True) fun _ _ _ => trivial
    have e1 : fam m n d e (Prescribed π) = univ.filter fun Y : Fin m → Fin n → Bool => Regular d e Y ∧ True ∧ ∀ i, Y i (π i) = true := by
      ext H; rw [mem_fam, mem_filter]; simp [Prescribed]
    rw [e1]
    convert this using 2 <;> first | rfl | congr!
  have a' : ∑ H ∈ fam m n d e (fun _ => True), (#{τ : Equiv.Perm (Fin n) | Prescribed π fun i j => H i (τ j)} : ℝ) =
      n ! * #(fam m n d e (Prescribed π)) := by exact_mod_cast a
  have t : (#(fam m n d e fun _ => True) : ℝ) = #{H : Fin m → Fin n → Bool | Regular d e H} := by
    congr 2; ext H; rw [mem_fam, mem_filter]; simp
  rw [mean_eq, pr_eq, sum_congr rfl fun H _ => column_permutation (d := d) π H, ← sum_div, ← sum_div, a', t]
  field_simp

end DiagonalLog
