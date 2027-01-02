module

public import Review.DiagonalLogProof.Eigen

@[expose] public section

/-! # e^(-b) R(H) = 1 + τ_4/4 + error, table by table and on average -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

/-- The constant b of Lemma 2.2. -/
def bb (m n d : ℕ) : ℝ := v m n d / 2 - v m n d * (2 + al n d + 3 * v m n d) / (12 * n)

/-- The deviation of e^(-b) R from 1 + τ_4/4. -/
def dv (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := Real.exp (-bb m n d) * R d H - 1 - tau d H 2 / 4

theorem exp_two (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have e1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg _)
  have l := Real.add_one_le_exp x
  rw [abs_of_nonneg (by linarith)]
  rcases le_or_gt |x| 1 with h | h
  · have := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
    nlinarith [sq_nonneg x]
  · have x2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    rcases lt_or_ge x 0 with h0 | h0
    · have h3 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      rw [abs_of_neg h0] at h
      nlinarith
    · rw [abs_of_nonneg h0]
      have := Real.exp_pos x
      nlinarith

theorem bb_abs {η : ℝ} (hη : 0 < η) (hn : 1 ≤ n) (hmn : m ≤ n) (h1 : η ≤ density n d) (h2 : density n d ≤ 1 - η) :
    |bb m n d| ≤ 1 / η + 1 / η * (2 + 4 * (1 / η)) := by
  obtain ⟨a0, a1, -⟩ := al_bounds hη h1 h2
  obtain ⟨v0, -, v2⟩ := v_bounds hη hn hmn h1 h2
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  rw [bb]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by positivity)]
    calc _ ≤ A * (2 + A + 3 * A) / 1 := by gcongr; linarith
      _ = _ := by ring

/-- One table with |T| ≤ 1/2. -/
theorem point {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H : Fin m → Fin n → Bool, Regular d e H → ‖T d H‖ ≤ 1 / 2 →
      |dv d H| ≤ C * (m / n ^ 3 + tau d H 2 / n + tau d H 3 + tau d H 2 ^ 2) := by
  obtain ⟨c, c0, hc⟩ := det_form (ρ := 1 / 2) hη (by norm_num)
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  set M := (c + 2) * (1 + 2 * A) with hM
  have M0 : 0 < M := by positivity
  set X := A + M with hX
  have X0 : 0 < X := by positivity
  refine ⟨(c + 2) + (2 * M * (c + 2) + 1) * Real.exp X, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 H h hT
  have hn := hm.trans hmn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨R0, b⟩ := hc m n d e hm hmn h1 h2 H h hT
  obtain ⟨G0, l1, l2, t2, t3, t32, t2v⟩ := logG (by norm_num) (by norm_num) hmn hn (pos_d hη h1) H h hT
  obtain ⟨v0, -, v2⟩ := v_bounds hη hn hmn h1 h2
  set p := tau d H 2 with hp
  set q := tau d H 3 with hq
  set E := (m : ℝ) / n ^ 3 + p / n + q with hE
  have g1 : 0 ≤ (m : ℝ) / n ^ 3 := by positivity
  have g2 : 0 ≤ p / n := by positivity
  have E0 : 0 ≤ E := by positivity
  have E1 : E ≤ 1 + 2 * A := by
    have k1 : (m : ℝ) / n ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have : (n : ℝ) ≤ n ^ 3 := by nlinarith [mul_nonneg n0.le (sub_nonneg.mpr n1), sq_nonneg (n - 1 : ℝ)]
      linarith
    have k2 : p / n ≤ p := div_le_self t2 n1
    linarith
  set x := Real.log (R d H) - bb m n d with hx
  have hx1 : |x - p / 4| ≤ (c + 2) * E := by
    have e : x - p / 4 = (Real.log (R d H) - Real.log (Gt d H) + v m n d * (2 + al n d + 3 * v m n d) / (12 * n)) +
        (Real.log (Gt d H) - (v m n d / 2 + p / 4)) := by rw [hx, bb]; ring
    rw [e]
    have f : |Real.log (Gt d H) - (v m n d / 2 + p / 4)| ≤ 2 * q := by
      rw [abs_of_nonneg l1]; refine l2.trans ?_
      norm_num; linarith
    refine (abs_add_le _ _).trans ((add_le_add b f).trans ?_)
    rw [hE]; nlinarith [mul_nonneg c0.le t3]
  have hx2 : |x| ≤ X := by
    have e : x = (x - p / 4) + p / 4 := by ring
    rw [e]
    have : (c + 2) * E ≤ M := by rw [hM]; gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ p / 4 by positivity)]; linarith
  have hs : x ^ 2 ≤ 2 * M * (c + 2) * E + p ^ 2 := by
    have e : x ^ 2 ≤ 2 * (x - p / 4) ^ 2 + 2 * (p / 4) ^ 2 := by nlinarith [sq_nonneg (x - p / 4 - p / 4)]
    have f : (x - p / 4) ^ 2 ≤ M * ((c + 2) * E) := by
      calc _ = |x - p / 4| ^ 2 := (sq_abs _).symm
        _ ≤ ((c + 2) * E) ^ 2 := by gcongr
        _ = ((c + 2) * E) * ((c + 2) * E) := by ring
        _ ≤ _ := by rw [hM]; gcongr
    nlinarith [sq_nonneg p]
  have ev : Real.exp (-bb m n d) * R d H = Real.exp x := by
    rw [hx, sub_eq_add_neg, Real.exp_add, Real.exp_log R0]; ring
  have e : dv d H = (Real.exp x - 1 - x) + (x - p / 4) := by rw [dv, ev]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (exp_two x) hx1).trans ?_)
  have h5 : x ^ 2 * Real.exp |x| ≤ (2 * M * (c + 2) * E + p ^ 2) * Real.exp X := by gcongr
  have e2 : (m : ℝ) / n ^ 3 + p / n + q + p ^ 2 = E + p ^ 2 := by rw [hE]
  rw [e2]
  have h6 : 0 ≤ 2 * M * (c + 2) * p ^ 2 * Real.exp X := by positivity
  have h7 : 0 ≤ E * Real.exp X := by positivity
  have h8 : 0 ≤ (c + 2) * p ^ 2 := by positivity
  refine (add_le_add_left h5 _).trans ?_
  nlinarith

/-- Any table. -/
theorem point_any {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H : Fin m → Fin n → Bool, Regular d e H → |dv d H| ≤ C * (1 / η) ^ n := by
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  set X := A + A * (2 + 4 * A) with hX
  refine ⟨Real.exp X + 1 + A ^ 2, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 H h
  have hn := hm.trans hmn
  have hb := bb_abs (m := m) hη hn hmn h1 h2
  obtain ⟨v0, -, v2⟩ := v_bounds hη hn hmn h1 h2
  have R1 := R_le hη hmn h1 (by linarith) H
  have R0 : 0 ≤ R d H := by
    have : 0 ≤ density n d := by linarith
    rw [R]; positivity
  have t0 := tau_nonneg (d := d) H hn hmn
  have t1 := tau_sq hn (pos_d hη h1) H h
  have t2 : tau d H 2 ≤ A ^ 2 := t1.trans (by gcongr)
  have A1 : 1 ≤ A := by rw [hA, le_div_iff₀ hη]; linarith
  have P1 : 1 ≤ A ^ n := one_le_pow₀ A1
  have e1 : Real.exp (-bb m n d) ≤ Real.exp X := Real.exp_le_exp.mpr ((neg_le_abs _).trans hb)
  have e2 : Real.exp (-bb m n d) * R d H ≤ Real.exp X * A ^ n := by gcongr
  have e3 : 0 ≤ Real.exp (-bb m n d) * R d H := by positivity
  have e4 : A ^ 2 ≤ A ^ 2 * A ^ n := le_mul_of_one_le_right (by positivity) P1
  have e5 : 0 ≤ A ^ 2 * A ^ n := by positivity
  have e6 : 0 ≤ Real.exp X * A ^ n := by positivity
  rw [dv, abs_le]
  constructor <;> nlinarith

end DiagonalLog
