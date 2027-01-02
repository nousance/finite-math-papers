module

public import Review.DiagonalLogProof.Tables

@[expose] public section

/-! # log R(H) for tables with |T| ≤ ρ -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

/-- G = det(1 - T T^t)^(-1/2). -/
def Gt (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := (1 - T d H * (T d H).transpose).det ^ (-(1 / 2) : ℝ)

/-- a = (1 - δ) / δ. -/
def al (n d : ℕ) : ℝ := (1 - density n d) / density n d

theorem v_eq : v m n d = al n d * m / n := rfl

theorem pos_d {η : ℝ} (hη : 0 < η) (h1 : η ≤ density n d) : 1 ≤ d := by
  by_contra hc
  have : d = 0 := by omega
  rw [this, density] at h1; simp at h1; linarith

theorem al_bounds {η : ℝ} (hη : 0 < η) (h1 : η ≤ density n d) (h2 : density n d ≤ 1 - η) :
    0 ≤ al n d ∧ al n d ≤ 1 / η ∧ |al n d - 1| ≤ 1 / η := by
  have d0 : 0 < density n d := by linarith
  have e : al n d = 1 / density n d - 1 := by rw [al]; field_simp
  have e1 : 1 / density n d ≤ 1 / η := one_div_le_one_div_of_le hη h1
  have e2 : 1 ≤ 1 / density n d := by rw [le_div_iff₀ d0]; linarith
  refine ⟨by rw [e]; linarith, by rw [e]; linarith, ?_⟩
  rw [e, abs_le]; constructor <;> linarith

theorem v_bounds {η : ℝ} (hη : 0 < η) (hn : 1 ≤ n) (hmn : m ≤ n) (h1 : η ≤ density n d) (h2 : density n d ≤ 1 - η) :
    0 ≤ v m n d ∧ v m n d ≤ 1 / η * (m / n) ∧ v m n d ≤ 1 / η := by
  obtain ⟨a0, a1, -⟩ := al_bounds hη h1 h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn' : (m : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hmn
  have h : v m n d = al n d * (m / n) := by rw [v_eq]; ring
  have h3 : al n d * (m / n) ≤ 1 / η * (m / n) := by gcongr
  refine ⟨by rw [h]; positivity, by rw [h]; exact h3, by rw [h]; exact h3.trans (mul_le_of_le_one_right (by positivity) hmn')⟩

theorem tau_nonneg (H : Fin m → Fin n → Bool) (hn : 1 ≤ n) (hmn : m ≤ n) : 0 ≤ tau d H 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, ← trace_pad hmn, show 1 + 1 = 2 by rfl]
  have := t4_eq (T := Tp d H); have h2 := t4_nonneg (T := Tp d H); linarith

/-- log G = v/2 + τ_4/4 + O(τ_6) with a nonnegative remainder; also τ_6 ≤ τ_4 ≤ v. -/
theorem logG {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (hmn : m ≤ n) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H)
    (hT : ‖T d H‖ ≤ ρ) : 0 < Gt d H ∧ 0 ≤ Real.log (Gt d H) - (v m n d / 2 + tau d H 2 / 4) ∧
      Real.log (Gt d H) - (v m n d / 2 + tau d H 2 / 4) ≤ 1 / (1 - ρ ^ 2) * tau d H 3 ∧ 0 ≤ tau d H 2 ∧ 0 ≤ tau d H 3 ∧
      tau d H 3 ≤ tau d H 2 ∧ tau d H 2 ≤ v m n d := by
  have T2 : ‖T d H‖ ^ 2 ≤ ρ ^ 2 := by have := norm_nonneg (T d H); gcongr
  obtain ⟨μ, hμ, tr, G0, lg, -⟩ := spectrum (T := Tp d H) r0 r1 (fun x => (op_pad hn hd H h hmn x).trans (by gcongr))
  have r2 : ρ ^ 2 < 1 := by nlinarith
  have k0 : 0 < 1 / (1 - ρ ^ 2) := by have : 0 < 1 - ρ ^ 2 := by linarith
                                      positivity
  rw [Gf_pad hmn] at G0 lg
  have e1 : ∑ l, μ l = v m n d := by
    have := tr (0 + 1); rw [trace_pad hmn, zero_add, tau_two hn hd H h] at this; rw [this]; simp
  have e2 : ∑ l, μ l ^ 2 = tau d H 2 := by have := tr (1 + 1); rw [trace_pad hmn] at this; exact this.symm
  have e3 : ∑ l, μ l ^ 3 = tau d H 3 := by have := tr (2 + 1); rw [trace_pad hmn] at this; exact this.symm
  have L := fun l => log_series (hμ l).1 (hμ l).2 r2
  have m0 := fun l => (hμ l).1
  have m1 : ∀ l, μ l ≤ 1 := fun l => (hμ l).2.trans r2.le
  have e : Real.log (Gt d H) = 1 / 2 * ∑ l, -Real.log (1 - μ l) := by rw [Gt, lg, sum_neg_distrib]; ring
  have eL : v m n d / 2 + tau d H 2 / 4 = 1 / 2 * ∑ l, (μ l + μ l ^ 2 / 2) := by
    rw [sum_add_distrib, ← sum_div, e1, e2]; ring
  have eU : v m n d / 2 + tau d H 2 / 4 + 1 / 2 * (1 / (1 - ρ ^ 2) * tau d H 3) = 1 / 2 * ∑ l, (μ l + μ l ^ 2 / 2 + 1 / (1 - ρ ^ 2) * μ l ^ 3) := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, e1, e2, e3]; ring
  have t3 : 0 ≤ tau d H 3 := by rw [← e3]; exact sum_nonneg fun l _ => pow_nonneg (m0 l) _
  refine ⟨G0, ?_, ?_, ?_, t3, ?_, ?_⟩
  · rw [eL, e, sub_nonneg]; gcongr with l _; exact (L l).1
  · have : Real.log (Gt d H) ≤ v m n d / 2 + tau d H 2 / 4 + 1 / 2 * (1 / (1 - ρ ^ 2) * tau d H 3) := by
      rw [eU, e]; gcongr with l _; exact (L l).2
    have : 0 ≤ 1 / (1 - ρ ^ 2) * tau d H 3 := by positivity
    linarith
  · rw [← e2]; positivity
  · rw [← e2, ← e3]; exact sum_le_sum fun l _ => pow_le_pow_of_le_one (m0 l) (m1 l) (by norm_num)
  · rw [← e2, ← e1]; exact sum_le_sum fun l _ => by have := m0 l; have := m1 l; nlinarith

/-- Lemma 2.2. -/
theorem det_form {η ρ : ℝ} (hη : 0 < η) (r1 : ρ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H : Fin m → Fin n → Bool, Regular d e H → ‖T d H‖ ≤ ρ →
      0 < R d H ∧ |Real.log (R d H) - Real.log (Gt d H) + v m n d * (2 + al n d + 3 * v m n d) / (12 * n)| ≤ C * (m / n ^ 3 + tau d H 2 / n) := by
  set r := max ρ (1 / 2) with hr
  have r0' : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have r1' : r < 1 := max_lt r1 (by norm_num)
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  obtain ⟨c, c0, hc⟩ := log_ratio A0 r0' r1'
  obtain ⟨c', c0', hc'⟩ := near_table hη
  set k := 1 / (1 - r ^ 2) with hk
  have k0 : 0 < k := by have : 0 < 1 - r ^ 2 := by nlinarith
                        positivity
  set K := (c + A) + (A + k * A) + A * (2 + 4 * A) with hK
  have K0 : 0 < K := by positivity
  refine ⟨c + K * c ^ 3, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 H h hT
  have hn : 1 ≤ n := hm.trans hmn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := pos_d hη h1
  have hT' : ‖T d H‖ ≤ r := hT.trans (le_max_left _ _)
  have hR : 0 < R d H := by
    obtain ⟨g, b⟩ := hc' m n d e hn hmn h1 h2 H h
    exact lt_of_lt_of_le (div_pos c0' (Real.sqrt_pos.mpr g)) b
  refine ⟨hR, ?_⟩
  obtain ⟨a0, a1, a2⟩ := al_bounds hη h1 h2
  obtain ⟨v0, v1, v2⟩ := v_bounds hη hn hmn h1 h2
  have τ0 := tau_nonneg (d := d) H hn hmn
  have g1 : 0 ≤ (m : ℝ) / n ^ 3 := by positivity
  have g2 : 0 ≤ tau d H 2 / n := by positivity
  rcases le_or_gt c n with hN | hN
  · have := (hc n m (Tp d H) (al n d) hm (good_pad hn hd H h hη h1 h2 hmn r0' r1' hT') (bin_pad hn hd H h hη h1 h2) a0 a1 a2 hN).2
    have tt : (((Tp d H).transpose * Tp d H) ^ 2).trace = tau d H 2 := trace_pad hmn H 1
    rw [pf_pad hmn hn hd, Gf_pad hmn, tr4, tt, ← v_eq] at this
    refine this.trans ?_
    have : 0 ≤ K * c ^ 3 * (m / n ^ 3 + tau d H 2 / n) := by positivity
    show c * (m / n ^ 3 + tau d H 2 / n) ≤ _
    linarith
  · have b1 := crude hη hmn hn h1 (by linarith) H hR
    obtain ⟨G0, l1, l2, _, t3, t32, t2v⟩ := logG r0' r1' hmn hn hd H h hT'
    have m0 : (0 : ℝ) ≤ m := by positivity
    have v3 : v m n d ≤ A * m := by
      refine v1.trans ?_; gcongr; exact div_le_self m0 n1
    have b2 : |Real.log (Gt d H)| ≤ (A + k * A) * m := by
      have : k * tau d H 3 ≤ k * (A * m) := by gcongr; linarith
      rw [abs_of_nonneg (by linarith)]; linarith
    have b3 : |v m n d * (2 + al n d + 3 * v m n d) / (12 * n)| ≤ A * (2 + 4 * A) * m := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ (A * m) * (2 + A + 3 * A) / 1 := by gcongr; linarith
        _ = _ := by ring
    have b1' : |Real.log (R d H)| ≤ (c + A) * m := b1.trans (by rw [mul_comm]; gcongr)
    have b4 : |Real.log (R d H) - Real.log (Gt d H) + v m n d * (2 + al n d + 3 * v m n d) / (12 * n)| ≤ K * m := by
      refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1' b2)) b3).trans (le_of_eq (by rw [hK]; ring)))
    have b5 : K * m ≤ K * c ^ 3 * (m / n ^ 3) := by
      have : (m : ℝ) = n ^ 3 * (m / n ^ 3) := by field_simp
      calc K * m = K * n ^ 3 * (m / n ^ 3) := by rw [mul_assoc, ← this]
        _ ≤ _ := by gcongr
    refine (b4.trans b5).trans ?_
    have := mul_nonneg c0.le g1
    have := mul_nonneg c0.le g2
    have : 0 ≤ K * c ^ 3 * (tau d H 2 / n) := by positivity
    nlinarith

end DiagonalLog
