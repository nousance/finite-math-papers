module

public import Review.DiagonalUpperProof.Fill

@[expose] public section

/-! # The average of log d, ..., log (d-k+1) is concave in k -/

set_option autoImplicit false

noncomputable section
namespace DiagonalUpper
open Finset
open scoped Nat Classical

/-- A concave sequence on 1, ..., d has a supporting line at e. -/
lemma support_line {d e : ℕ} (he : 1 ≤ e) (hd : e ≤ d) (u : ℕ → ℝ)
    (h : ∀ k, 1 ≤ k → k + 2 ≤ d → u (k + 2) - u (k + 1) ≤ u (k + 1) - u k) :
    ∃ s : ℝ, ∀ k, 1 ≤ k → k ≤ d → u k ≤ u e + s * (k - e) := by
  have mono : ∀ i j, 1 ≤ i → i ≤ j → j + 1 ≤ d → u (j + 1) - u j ≤ u (i + 1) - u i := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih => intro hd; exact (h j (by omega) (by omega)).trans (ih (by omega))
  obtain ⟨s, s1, s2⟩ : ∃ s : ℝ, (∀ i, 1 ≤ i → i < e → s ≤ u (i + 1) - u i) ∧ ∀ i, e ≤ i → i < d → u (i + 1) - u i ≤ s := by
    rcases hd.lt_or_eq with hd | hd
    · exact ⟨u (e + 1) - u e, fun i h1 h2 => mono i e h1 h2.le hd, fun i h1 h2 => mono e i he h1 h2⟩
    · refine ⟨u (e - 1 + 1) - u (e - 1), fun i h1 h2 => mono i (e - 1) h1 (by omega) (by omega), fun i h1 h2 => by omega⟩
  refine ⟨s, fun k h1 h2 => ?_⟩
  rcases le_total e k with c | c
  · induction k, c using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have a := ih (by omega) (by omega)
      have b := s2 k hk (by omega)
      push_cast; linarith
  · obtain ⟨r, hr⟩ : ∃ r, e = k + r := ⟨e - k, by omega⟩
    have : ∀ r, k + r ≤ e → u k ≤ u (k + r) - s * r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have a := ih (by omega)
        have b := s1 (k + r) (by omega) (by omega)
        rw [← add_assoc]; push_cast; linarith
    have := this r (by omega)
    rw [← hr] at this
    have e2 : (e : ℝ) = k + r := by exact_mod_cast hr
    rw [e2]; linarith

lemma log_gap {d t : ℕ} (h : t + 2 ≤ d - 1) : Real.log ((d - t : ℕ) : ℝ) - Real.log ((d - (t + 1) : ℕ) : ℝ) ≤
    Real.log ((d - (t + 1) : ℕ) : ℝ) - Real.log ((d - (t + 2) : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N, N = d - (t + 2) := ⟨_, rfl⟩
  have N1 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [show d - t = N + 2 by omega, show d - (t + 1) = N + 1 by omega, ← hN]
  push_cast
  have a : Real.log ((N : ℝ) + 2) + Real.log N ≤ Real.log (N + 1) + Real.log (N + 1) := by
    rw [← Real.log_mul (by positivity) N1.ne', ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  linarith

lemma phi_step {d k : ℕ} (hk : 1 ≤ k) (h : k + 2 ≤ d) : phi d (k + 2) - phi d (k + 1) ≤ phi d (k + 1) - phi d k := by
  set a : ℕ → ℝ := fun t => Real.log ((d - t : ℕ) : ℝ) with ha
  have ls : ∀ k, logs d (k + 1) = logs d k + a k := fun k => sum_range_succ _ _
  have T : ∀ k, k + 2 ≤ d → 2 * (logs d k - k * a k) ≤ k * (k + 1) * (a k - a (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; simp [logs]
    | succ k ih =>
      intro h
      have b := ih (by omega)
      have c := log_gap (d := d) (t := k) (by omega)
      change a k - a (k + 1) ≤ a (k + 1) - a (k + 2) at c
      rw [ls]
      have c2 := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ (k + 1) * (k + 2) by positivity)
      push_cast
      rw [show k + 1 + 1 = k + 2 from rfl]
      linarith
  have t := T k h
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have p0 := mul_phi d k
  have p1 := mul_phi d (k + 1)
  have p2 := mul_phi d (k + 2)
  have l1 := ls k
  have l2 := ls (k + 1)
  rw [show k + 1 + 1 = k + 2 from rfl] at l2
  push_cast at p1 p2
  -- multiply by k (k+1) (k+2)
  have key : (k : ℝ) * (k + 1) * (k + 2) * (phi d (k + 2) - phi d (k + 1)) ≤ (k : ℝ) * (k + 1) * (k + 2) * (phi d (k + 1) - phi d k) := by
    have e1 : (k : ℝ) * (k + 1) * (k + 2) * phi d (k + 2) = k * (k + 1) * (logs d k + a k + a (k + 1)) := by
      rw [← l1, ← l2, ← p2]; ring
    have e2 : (k : ℝ) * (k + 1) * (k + 2) * phi d (k + 1) = k * (k + 2) * (logs d k + a k) := by
      rw [← l1, ← p1]; ring
    have e3 : (k : ℝ) * (k + 1) * (k + 2) * phi d k = (k + 1) * (k + 2) * logs d k := by rw [← p0]; ring
    rw [mul_sub, mul_sub, e1, e2, e3]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

lemma phi_line {d e : ℕ} (he : 1 ≤ e) (hd : e ≤ d) :
    ∃ s : ℝ, ∀ k, 1 ≤ k → k ≤ d → phi d k ≤ phi d e + s * (k - e) :=
  support_line he hd _ fun _ h1 h2 => phi_step h1 h2

lemma log_desc {d e : ℕ} (h : e ≤ d) : Real.log (d.descFactorial e : ℝ) = logs d e := by
  induction e with
  | zero => simp [logs]
  | succ e ih =>
    have p : (0 : ℝ) < ((d - e : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - e)
    have q : (0 : ℝ) < (d.descFactorial e : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun c => by rw [Nat.descFactorial_eq_zero_iff_lt] at c; omega
    rw [Nat.descFactorial_succ, Nat.cast_mul, Real.log_mul p.ne' q.ne', ih (by omega), logs, logs, sum_range_succ, add_comm]

end DiagonalUpper
