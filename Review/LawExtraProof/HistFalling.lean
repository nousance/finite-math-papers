module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Falling factorials of length `O(√N)`, with explicit error terms. -/

noncomputable section
namespace FiniteMath.LawHistogram
open Finset

theorem log_one_add_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hp : 0 < 1 + u := by linarith
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    have : 1 - (1 + u)⁻¹ - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by
      field_simp
      ring
    have h3 : 0 ≤ u ^ 2 * (1 + 2 * u) / (1 + u) :=
      div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) hp.le
    linarith
  · have := Real.log_le_sub_one_of_pos hp
    linarith

/-- The first two terms of the logarithm of a falling factorial. -/
theorem log_descFactorial {N b : ℕ} (h : 2 * b ≤ N) (hN : 0 < N) :
    0 < N.descFactorial b ∧
    |Real.log (N.descFactorial b) - (b * Real.log N - (b : ℝ) ^ 2 / (2 * N))| ≤
      b / (2 * N) + 2 * (b : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ c ≤ b, 0 < N.descFactorial c ∧
      Real.log (N.descFactorial c) ≤ c * Real.log N - (c : ℝ) * (c - 1) / (2 * N) ∧
      c * Real.log N - (c : ℝ) * (c - 1) / (2 * N) - c * (2 * ((b : ℝ) / N) ^ 2) ≤
        Real.log (N.descFactorial c) := by
    intro c
    induction c with
    | zero => intro _; simp
    | succ c ih =>
      intro hc
      obtain ⟨hpos, hup, hlo⟩ := ih (by omega)
      have hcN : c < N := by omega
      have hfac : ((N.descFactorial (c + 1) : ℕ) : ℝ) = (N - c) * N.descFactorial c := by
        rw [Nat.descFactorial_succ]
        push_cast [Nat.cast_sub hcN.le]
        ring
      have hd : (0 : ℝ) < N - c := by
        have : (c : ℝ) < N := by exact_mod_cast hcN
        linarith
      have hq : (0 : ℝ) < N.descFactorial c := by exact_mod_cast hpos
      set u : ℝ := (c : ℝ) / N with hu
      have hcb : (c : ℝ) ≤ b := by exact_mod_cast (by omega : c ≤ b)
      have hu0 : 0 ≤ u := by positivity
      have hub : u ≤ b / N := by rw [hu]; gcongr
      have hu2 : u ≤ 1 / 2 := by
        rw [hu, div_le_div_iff₀ hN' (by norm_num)]
        exact_mod_cast (by omega : c * 2 ≤ 1 * N)
      have hb := log_one_add_bounds (u := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu2)
      have hl : Real.log (N - c) = Real.log N + Real.log (1 + -u) := by
        rw [← Real.log_mul hN'.ne' (by linarith)]
        congr 1
        rw [hu]
        field_simp
        ring
      have hlog : Real.log (N.descFactorial (c + 1) : ℕ) =
          Real.log N + Real.log (1 + -u) + Real.log (N.descFactorial c) := by
        rw [hfac, Real.log_mul hd.ne' hq.ne', hl]
      have hsum : ((c + 1 : ℕ) : ℝ) * (((c + 1 : ℕ) : ℝ) - 1) / (2 * N) =
          (c : ℝ) * (c - 1) / (2 * N) + u := by
        rw [hu]
        push_cast
        field_simp
        ring
      have hsq : u ^ 2 ≤ ((b : ℝ) / N) ^ 2 := by gcongr
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
      · rw [hlog, hsum]
        push_cast
        linarith [hb.2]
      · rw [hlog, hsum]
        push_cast
        nlinarith [hb.1]
  obtain ⟨h0, h1, h2⟩ := key b le_rfl
  refine ⟨h0, ?_⟩
  have e1 : (b : ℝ) * (b - 1) / (2 * N) = (b : ℝ) ^ 2 / (2 * N) - b / (2 * N) := by ring
  have e2 : (b : ℝ) * (2 * ((b : ℝ) / N) ^ 2) = 2 * (b : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
    rw [div_pow]; ring
  have p1 : (0 : ℝ) ≤ b / (2 * N) := by positivity
  have p2 : (0 : ℝ) ≤ 2 * (b : ℝ) ^ 3 / (N : ℝ) ^ 2 := by positivity
  rw [e1] at h1 h2
  rw [e2] at h2
  rw [abs_le]
  constructor <;> linarith

/-- One letter: `N = n²w + nz` occurrences, of which `b ≤ sn` are used. -/
theorem log_letter {w B : ℝ} (hw : 0 < w) (hB : 0 ≤ B) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → 2 * B / w ≤ n → 4 * s / w ≤ n → ∀ N b : ℕ, ∀ z : ℝ, |z| ≤ B →
      (N : ℝ) = (n : ℝ) ^ 2 * w + n * z → b ≤ s * n →
      0 < N ∧ 0 < N.descFactorial b ∧
      |Real.log (N.descFactorial b) -
        (b * Real.log ((n : ℝ) ^ 2 * w) + ((b : ℝ) / n * z / w - ((b : ℝ) / n) ^ 2 / (2 * w)))| ≤
        C / n := by
  refine ⟨s / w + 8 * s ^ 3 / w ^ 2 + 2 * s * B ^ 2 / w ^ 2 + s ^ 2 * B / w ^ 2, by positivity, ?_⟩
  intro n hn hnB hns N b z hz hN hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (b : ℝ) ≤ s * n := by exact_mod_cast hb
  set u : ℝ := z / (n * w) with hu
  have hub : |u| ≤ B / (n * w) := by
    rw [hu, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) * w)]
    gcongr
  have hu2 : |u| ≤ 1 / 2 := by
    refine hub.trans ?_
    rw [div_le_iff₀ hw] at hnB
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨hu3, hu4⟩ := abs_le.1 hu2
  have hNu : (N : ℝ) = (n : ℝ) ^ 2 * w * (1 + u) := by
    rw [hN, hu]
    field_simp
  have hNlow : (n : ℝ) ^ 2 * w / 2 ≤ N := by
    rw [hNu]
    have : 0 < (n : ℝ) ^ 2 * w := by positivity
    nlinarith
  have hNpos' : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNlow
  have hNpos : 0 < N := by exact_mod_cast hNpos'
  have h2b : 2 * b ≤ N := by
    have : 2 * (b : ℝ) ≤ N := by
      rw [div_le_iff₀ hw] at hns
      nlinarith
    exact_mod_cast this
  obtain ⟨hdpos, hd⟩ := log_descFactorial h2b hNpos
  refine ⟨hNpos, hdpos, ?_⟩
  have hlogN : Real.log N = Real.log ((n : ℝ) ^ 2 * w) + Real.log (1 + u) := by
    rw [hNu, Real.log_mul (by positivity) (by linarith)]
  obtain ⟨hl1, hl2⟩ := log_one_add_bounds hu2
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have husq : u ^ 2 ≤ (B / (n * w)) ^ 2 := by
    rw [← sq_abs u]
    gcongr
  -- the four errors
  have e1 : (b : ℝ) / (2 * N) ≤ s / w / n := by
    calc (b : ℝ) / (2 * N) ≤ (s * n) / (2 * ((n : ℝ) ^ 2 * w / 2)) := by gcongr
      _ = _ := by field_simp
  have e2 : 2 * (b : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ 8 * s ^ 3 / w ^ 2 / n := by
    calc 2 * (b : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ 2 * (s * n) ^ 3 / ((n : ℝ) ^ 2 * w / 2) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have e3 : |b * Real.log (1 + u) - b * u| ≤ 2 * s * B ^ 2 / w ^ 2 / n := by
    have : |b * Real.log (1 + u) - b * u| ≤ b * (2 * u ^ 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hb0]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hb0
      · linarith
      · nlinarith [sq_nonneg u]
    refine this.trans ?_
    calc (b : ℝ) * (2 * u ^ 2) ≤ (s * n) * (2 * (B / (n * w)) ^ 2) := by gcongr
      _ = _ := by field_simp
  have e4 : |(b : ℝ) ^ 2 / (2 * N) - ((b : ℝ) / n) ^ 2 / (2 * w)| ≤ s ^ 2 * B / w ^ 2 / n := by
    have h1 : (b : ℝ) ^ 2 / (2 * N) - ((b : ℝ) / n) ^ 2 / (2 * w) =
        -(u * ((b : ℝ) ^ 2 / (2 * N))) := by
      have : (1 + u) ≠ 0 := by linarith
      rw [hNu]
      field_simp
      ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ) ^ 2 / (2 * N))]
    calc |u| * ((b : ℝ) ^ 2 / (2 * N)) ≤
          B / (n * w) * ((s * n) ^ 2 / (2 * ((n : ℝ) ^ 2 * w / 2))) := by gcongr
      _ = _ := by field_simp
  have hbu : (b : ℝ) * u = (b : ℝ) / n * z / w := by rw [hu]; field_simp
  have hsplit : Real.log (N.descFactorial b) -
        (b * Real.log ((n : ℝ) ^ 2 * w) + ((b : ℝ) / n * z / w - ((b : ℝ) / n) ^ 2 / (2 * w))) =
      (Real.log (N.descFactorial b) - (b * Real.log N - (b : ℝ) ^ 2 / (2 * N))) +
      (b * Real.log (1 + u) - b * u) -
      ((b : ℝ) ^ 2 / (2 * N) - ((b : ℝ) / n) ^ 2 / (2 * w)) := by
    rw [hlogN, ← hbu]
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  have : (s / w + 8 * s ^ 3 / w ^ 2 + 2 * s * B ^ 2 / w ^ 2 + s ^ 2 * B / w ^ 2) / n =
      s / w / n + 8 * s ^ 3 / w ^ 2 / n + 2 * s * B ^ 2 / w ^ 2 / n + s ^ 2 * B / w ^ 2 / n := by
    ring
  rw [this]
  linarith

/-- The total: `sn` draws out of `n²`. -/
theorem log_total (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → 2 * s ≤ n →
      0 < (n ^ 2).descFactorial (s * n) ∧
      |Real.log ((n ^ 2).descFactorial (s * n)) -
        ((s * n : ℕ) * Real.log ((n : ℝ) ^ 2) - (s : ℝ) ^ 2 / 2)| ≤ C / n := by
  refine ⟨s + 2 * s ^ 3, by positivity, ?_⟩
  intro n hn hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := log_descFactorial (N := n ^ 2) (b := s * n) (by nlinarith) (by positivity)
  refine ⟨h1, ?_⟩
  push_cast at h2 ⊢
  have e1 : ((s : ℝ) * n) ^ 2 / (2 * (n : ℝ) ^ 2) = (s : ℝ) ^ 2 / 2 := by field_simp
  rw [e1] at h2
  refine h2.trans ?_
  have e2 : (s : ℝ) * n / (2 * (n : ℝ) ^ 2) + 2 * ((s : ℝ) * n) ^ 3 / ((n : ℝ) ^ 2) ^ 2 =
      (s / 2 + 2 * s ^ 3) / n := by field_simp
  rw [e2]
  gcongr
  have : (0 : ℝ) ≤ s := by positivity
  linarith

end FiniteMath.LawHistogram
