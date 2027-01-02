module

public import Review.DiagonalLogProof.Response

@[expose] public section

/-! # Theorem 2.1 and the upper half of Theorem 1.1 -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open scoped Classical Matrix.Norms.L2Operator Nat

variable {m n d e : ℕ}

theorem eps_sq {L : ℝ} (hn : 1 ≤ n) (hmn : m ≤ n) (L0 : 0 ≤ L) (hL : L ≤ n ^ 2) :
    ((m : ℝ) / n ^ 2 + L ^ 2 / n ^ 4) ^ 2 ≤ 2 * (m / n ^ 3 + L ^ 3 / n ^ 6) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have k1 : ((m : ℝ) / n ^ 2) ^ 2 ≤ (m : ℝ) / n ^ 3 := by
    calc ((m : ℝ) / n ^ 2) ^ 2 = (m : ℝ) / n ^ 3 * (m / n) := by field_simp
      _ ≤ (m : ℝ) / n ^ 3 * 1 := by gcongr; rw [div_le_one n0]; exact hmn'
      _ = _ := by ring
  have k2 : (L ^ 2 / (n : ℝ) ^ 4) ^ 2 ≤ L ^ 3 / n ^ 6 := by
    calc (L ^ 2 / (n : ℝ) ^ 4) ^ 2 = L ^ 3 / n ^ 6 * (L / n ^ 2) := by field_simp
      _ ≤ L ^ 3 / n ^ 6 * 1 := by gcongr; rw [div_le_one (by positivity)]; exact hL
      _ = _ := by ring
  nlinarith [sq_nonneg ((m : ℝ) / n ^ 2 - L ^ 2 / n ^ 4)]

theorem log_low {x c : ℝ} (c0 : 0 < c) (hx : c ≤ x) : |Real.log x - (x - 1)| ≤ (x - 1) ^ 2 / c := by
  have x0 : 0 < x := by linarith
  have a := Real.log_le_sub_one_of_pos x0
  have b := Real.one_sub_inv_le_log_of_pos x0
  have h : 1 - x⁻¹ = (x - 1) - (x - 1) ^ 2 / x := by field_simp; ring
  have k : (x - 1) ^ 2 / x ≤ (x - 1) ^ 2 / c := by gcongr
  have k0 : 0 ≤ (x - 1) ^ 2 / c := by positivity
  rw [abs_le]; constructor <;> linarith

/-- Δ. -/
def Dl (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := tau d H 2 - v m n d ^ 2 / (m - 1)

/-- The unconditional mean: its size and its logarithm. -/
theorem base {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → (∃ H : Fin m → Fin n → Bool, Regular d e H) →
      c ≤ Real.exp (-bb m n d) * mean m n d e (fun _ => True) (R d) ∧
      |Real.exp (-bb m n d) * mean m n d e (fun _ => True) (R d) - 1 - mean m n d e (fun _ => True) (fun H => tau d H 2) / 4| ≤ C * (m / n ^ 3) ∧
      0 ≤ mean m n d e (fun _ => True) (fun H => tau d H 2) ∧
      mean m n d e (fun _ => True) (fun H => tau d H 2) ≤ C * (m / n ^ 2) ∧
      |mean m n d e (fun _ => True) (fun H => tau d H 2) - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n| ≤ C * (m / n ^ 3) ∧
      |Real.log (mean m n d e (fun _ => True) (R d)) - (bb m n d + (v m n d ^ 2 / (m - 1) + v m n d ^ 2 / n) / 4)| ≤ C * (m / n ^ 3) := by
  obtain ⟨κ, C, κ0, κ1, C0, h⟩ := averages hη
  obtain ⟨C', C0', h'⟩ := mean_tau hη hw
  obtain ⟨c, c0, hc⟩ := lower_mean hη
  refine ⟨C + C' + (2 * C) ^ 2 / c * 2, c, by positivity, c0, ?_⟩
  intro m n d e hm hmn h1 h2 hex
  have hn := hm.trans hmn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pt := pr_true hex
  obtain ⟨f0, -, -⟩ := fam_pos pt
  obtain ⟨a1, a2⟩ := h m n d e hm hmn h1 h2 _ 0 pt (by positivity)
  have a3 := (mean_dv f0).trans a1
  obtain ⟨H0, hH0⟩ := hex
  have a4 := h' m n d e (two_rows hη hm hn h1 h2 H0 hH0) hmn h1 h2 _ 0 pt
  have q := hc m n d e hm hmn h1 h2 ⟨H0, hH0⟩
  have e1 : (m : ℝ) / n ^ 3 + 0 ^ 3 / n ^ 6 = m / n ^ 3 := by simp
  have e2 : (m : ℝ) / n ^ 2 + 0 ^ 2 / n ^ 4 = m / n ^ 2 := by simp
  have e3 : (m : ℝ) * Real.sqrt (1 + 0) / n ^ 3 + 0 / n ^ 3 + 0 ^ 2 / n ^ 4 = m / n ^ 3 := by simp
  rw [e1] at a3; rw [e2] at a2; rw [e3] at a4
  have s0 : 0 ≤ mean m n d e (fun _ => True) (fun H => tau d H 2) := le_mean f0 fun H _ _ => tau_nonneg H hn hmn
  set Q := Real.exp (-bb m n d) * mean m n d e (fun _ => True) (R d) with hQ
  set S := mean m n d e (fun _ => True) (fun H => tau d H 2) with hS
  have g3 : 0 ≤ (m : ℝ) / n ^ 3 := by positivity
  have g2 : 0 ≤ (m : ℝ) / n ^ 2 := by positivity
  have z : 0 ≤ (2 * C) ^ 2 / c * 2 := by positivity
  have r0 : 0 < mean m n d e (fun _ => True) (R d) := by
    have := lt_of_lt_of_le c0 q
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp this
  have lQ : Real.log Q = Real.log (mean m n d e (fun _ => True) (R d)) - bb m n d := by
    rw [hQ, Real.log_mul (Real.exp_pos _).ne' r0.ne', Real.log_exp]; ring
  have mono : ∀ x : ℝ, 0 ≤ x → C * x ≤ (C + C' + (2 * C) ^ 2 / c * 2) * x := fun x hx => by gcongr; linarith
  have mono' : ∀ x : ℝ, 0 ≤ x → C' * x ≤ (C + C' + (2 * C) ^ 2 / c * 2) * x := fun x hx => by gcongr; linarith
  refine ⟨q, a3.trans (mono _ g3), s0, a2.trans (mono _ g2), a4.trans (mono' _ g3), ?_⟩
  have g23 : (m : ℝ) / n ^ 3 ≤ m / n ^ 2 := by gcongr; norm_num
  have q1 : |Q - 1| ≤ 2 * C * (m / n ^ 2) := by
    have e : Q - 1 = (Q - 1 - S / 4) + S / 4 := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ S / 4 by positivity)]
    have : C * (m / n ^ 3) ≤ C * (m / n ^ 2) := by gcongr
    linarith
  have q2 : (Q - 1) ^ 2 / c ≤ (2 * C) ^ 2 / c * 2 * (m / n ^ 3) := by
    have es := eps_sq (n := n) (L := 0) hn hmn le_rfl (by positivity)
    rw [e1, e2] at es
    calc (Q - 1) ^ 2 / c = |Q - 1| ^ 2 / c := by rw [sq_abs]
      _ ≤ (2 * C * (m / n ^ 2)) ^ 2 / c := by gcongr
      _ = (2 * C) ^ 2 / c * (m / n ^ 2) ^ 2 := by ring
      _ ≤ (2 * C) ^ 2 / c * (2 * (m / n ^ 3)) := by gcongr
      _ = _ := by ring
  have l := (log_low c0 q).trans q2
  have e : Real.log (mean m n d e (fun _ => True) (R d)) - (bb m n d + (v m n d ^ 2 / (m - 1) + v m n d ^ 2 / n) / 4) =
      (Real.log Q - (Q - 1)) + (Q - 1 - S / 4) + (S - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n) / 4 := by rw [lQ]; ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have : 0 ≤ C' * (m / n ^ 3) := by positivity
  linarith

/-- (signed), in terms of R. -/
theorem signed {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (F : (Fin m → Fin n → Bool) → Prop) (L : ℝ), pr m n d e F = Real.exp (-L) → L ≤ κ * n ^ 2 →
      |mean m n d e F (R d) / mean m n d e (fun _ => True) (R d) - (1 + 1 / 4 * (mean m n d e F (Dl d) - v m n d ^ 2 / n))| ≤
        C * (m / n ^ 3 + L ^ 3 / n ^ 6) := by
  obtain ⟨κ, C, κ0, κ1, C0, h⟩ := averages hη
  obtain ⟨B, c, B0, c0, hb⟩ := base hη hw
  refine ⟨κ, (C + B + (C + B) * (B * 2)) / c + B, κ0, κ1, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 F L hL hLn
  have hn := hm.trans hmn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨f0, -, L0⟩ := fam_pos hL
  have hex : ∃ H : Fin m → Fin n → Bool, Regular d e H := by
    obtain ⟨H, hH⟩ := card_pos.mp (by exact_mod_cast f0 : 0 < #(fam m n d e F))
    exact ⟨H, (mem_fam.mp hH).1⟩
  obtain ⟨a1, a2⟩ := h m n d e hm hmn h1 h2 F L hL hLn
  have a3 := (mean_dv f0).trans a1
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := hb m n d e hm hmn h1 h2 hex
  have s0 : 0 ≤ mean m n d e F (fun H => tau d H 2) := le_mean f0 fun H _ _ => tau_nonneg H hn hmn
  have es := eps_sq (m := m) hn hmn L0 (hLn.trans (mul_le_of_le_one_left (by positivity) κ1))
  have eD : mean m n d e F (Dl d) = mean m n d e F (fun H => tau d H 2) - v m n d ^ 2 / (m - 1) := by
    have := mean_lin f0 (fun H => tau d H 2) (fun _ => 0) 1 0 (-(v m n d ^ 2 / (m - 1)))
    have e : (Dl d : (Fin m → Fin n → Bool) → ℝ) = fun H => 1 * tau d H 2 + 0 * 0 + -(v m n d ^ 2 / (m - 1)) := by funext H; rw [Dl]; ring
    rw [e, this]; ring
  have eM : mean m n d e F (R d) / mean m n d e (fun _ => True) (R d) =
      (Real.exp (-bb m n d) * mean m n d e F (R d)) / (Real.exp (-bb m n d) * mean m n d e (fun _ => True) (R d)) :=
    (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm
  rw [eM, eD]
  set P := Real.exp (-bb m n d) * mean m n d e F (R d) with hP
  set Q := Real.exp (-bb m n d) * mean m n d e (fun _ => True) (R d) with hQ
  set S := mean m n d e F (fun H => tau d H 2) with hS
  set S0 := mean m n d e (fun _ => True) (fun H => tau d H 2) with hS0
  set ε3 := (m : ℝ) / n ^ 3 + L ^ 3 / n ^ 6 with hε3
  set ε2 := (m : ℝ) / n ^ 2 + L ^ 2 / n ^ 4 with hε2
  have q3 : (m : ℝ) / n ^ 3 ≤ ε3 := by rw [hε3]; have : 0 ≤ L ^ 3 / (n : ℝ) ^ 6 := by positivity
                                       linarith
  have q2 : (m : ℝ) / n ^ 2 ≤ ε2 := by rw [hε2]; have : 0 ≤ L ^ 2 / (n : ℝ) ^ 4 := by positivity
                                       linarith
  have g23 : (m : ℝ) / n ^ 3 ≤ m / n ^ 2 := by gcongr; norm_num
  have ε20 : 0 ≤ ε2 := by positivity
  have ε30 : 0 ≤ ε3 := by positivity
  have Q0 : 0 < Q := lt_of_lt_of_le c0 b1
  have t1 : |Q - 1| ≤ B * 2 * ε2 := by
    have e : Q - 1 = (Q - 1 - S0 / 4) + S0 / 4 := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ S0 / 4 by positivity)]
    have k1 : B * (m / n ^ 3) ≤ B * ε2 := by gcongr; exact g23.trans q2
    have k2 : B * (m / n ^ 2) ≤ B * ε2 := by gcongr
    linarith
  have t2 : |S - S0| ≤ (C + B) * ε2 := by
    have k2 : B * (m / n ^ 2) ≤ B * ε2 := by gcongr
    have : 0 ≤ B * ε2 := by positivity
    have : 0 ≤ C * ε2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have t3 : |(P - 1 - S / 4) - (Q - 1 - S0 / 4) - (S - S0) / 4 * (Q - 1)| ≤ (C + B + (C + B) * (B * 2)) * ε3 := by
    refine (abs_sub _ _).trans ?_
    have k1 : |(S - S0) / 4 * (Q - 1)| ≤ (C + B) * (B * 2) * ε3 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc _ ≤ (C + B) * ε2 / 4 * (B * 2 * ε2) := by gcongr
        _ = (C + B) * (B * 2) / 4 * ε2 ^ 2 := by ring
        _ ≤ (C + B) * (B * 2) / 4 * (2 * ε3) := by gcongr
        _ ≤ _ := by have : 0 ≤ (C + B) * (B * 2) * ε3 := by positivity
                    linarith
    have k2 : B * (m / n ^ 3) ≤ B * ε3 := by gcongr
    have := abs_sub (P - 1 - S / 4) (Q - 1 - S0 / 4)
    linarith
  have e : P / Q - (1 + 1 / 4 * (S - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n)) =
      ((P - 1 - S / 4) - (Q - 1 - S0 / 4) - (S - S0) / 4 * (Q - 1)) / Q - (S0 - v m n d ^ 2 / (m - 1) - v m n d ^ 2 / n) / 4 := by
    field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos Q0, abs_div _ (4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 4), add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ (C + B + (C + B) * (B * 2)) * ε3 / c := by gcongr
      _ = _ := by ring
  · have k2 : B * (m / n ^ 3) ≤ B * ε3 := by gcongr
    have : 0 ≤ B * (m / n ^ 3) := by positivity
    linarith

/-- (transfer), in terms of R. -/
theorem transfer {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (F : (Fin m → Fin n → Bool) → Prop) (L : ℝ), pr m n d e F = Real.exp (-L) → L ≤ κ * n ^ 2 →
      |mean m n d e F (R d) / mean m n d e (fun _ => True) (R d) - 1| ≤ C * (m * Real.sqrt (1 + L) / n ^ 3 + L / n ^ 3 + L ^ 2 / n ^ 4) := by
  obtain ⟨κ, C, κ0, κ1, C0, h⟩ := signed hη hw
  obtain ⟨B, B0, hB⟩ := mean_tau hη hw
  refine ⟨κ, C + B, κ0, κ1, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 F L hL hLn
  have hn := hm.trans hmn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨f0, -, L0⟩ := fam_pos hL
  obtain ⟨H, hH⟩ := card_pos.mp (by exact_mod_cast f0 : 0 < #(fam m n d e F))
  have a := h m n d e hm hmn h1 h2 F L hL hLn
  have b := hB m n d e (two_rows hη hm hn h1 h2 H (mem_fam.mp hH).1) hmn h1 h2 F L hL
  have eD : mean m n d e F (Dl d) = mean m n d e F (fun H => tau d H 2) - v m n d ^ 2 / (m - 1) := by
    have := mean_lin f0 (fun H => tau d H 2) (fun _ => 0) 1 0 (-(v m n d ^ 2 / (m - 1)))
    have e : (Dl d : (Fin m → Fin n → Bool) → ℝ) = fun H => 1 * tau d H 2 + 0 * 0 + -(v m n d ^ 2 / (m - 1)) := by funext H; rw [Dl]; ring
    rw [e, this]; ring
  rw [eD] at a
  set E := (m : ℝ) * Real.sqrt (1 + L) / n ^ 3 + L / n ^ 3 + L ^ 2 / n ^ 4 with hE
  have s1 : 1 ≤ Real.sqrt (1 + L) := by rw [Real.one_le_sqrt]; linarith
  have k : (m : ℝ) / n ^ 3 + L ^ 3 / n ^ 6 ≤ E := by
    have a1 : (m : ℝ) / n ^ 3 ≤ m * Real.sqrt (1 + L) / n ^ 3 := by gcongr; exact le_mul_of_one_le_right (by positivity) s1
    have a2 : 0 ≤ L / (n : ℝ) ^ 3 := by positivity
    have a3 : L ^ 3 / (n : ℝ) ^ 6 ≤ L ^ 2 / n ^ 4 := by
      calc L ^ 3 / (n : ℝ) ^ 6 = L ^ 2 / n ^ 4 * (L / n ^ 2) := by field_simp
        _ ≤ L ^ 2 / n ^ 4 * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact hLn.trans (mul_le_of_le_one_left (by positivity) κ1)
        _ = _ := by ring
    linarith
  have a' := a.trans (mul_le_mul_of_nonneg_left k C0.le)
  have E0 : 0 ≤ E := by positivity
  have BE : 0 ≤ B * E := by positivity
  rw [abs_le] at a' b ⊢
  constructor <;> linarith [a'.1, a'.2, b.1, b.2]

end DiagonalLog
