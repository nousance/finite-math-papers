module

public import Review.BallsGroupsProof.Test

@[expose] public section

/-! # The frequency test, with explicit rates -/

noncomputable section
namespace BallsGroup
open Finset Filter Topology
open BallsStrip (tables)
open scoped Classical

lemma log_pow_small (k : ℕ) {s : ℝ} (s0 : 0 < s) : Tendsto (fun n : ℕ => Real.log n ^ k / (n : ℝ) ^ s) atTop (𝓝 0) := by
  have := (isLittleO_log_rpow_rpow_atTop (s := s) (k : ℝ) s0).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast] at this
  exact this.comp tendsto_natCast_atTop_atTop

lemma log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- For large n: 0 < width, width + 1 ≤ 3 log n, 1 ≤ log n. -/
lemma width_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 0 < width n ∧ (width n : ℝ) ≤ 2 * Real.log n := by
  filter_upwards [log_top.eventually_ge_atTop 1] with n hn
  refine ⟨hn, Nat.ceil_pos.2 (by positivity), ?_⟩
  have : (width n : ℝ) < Real.log n ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have : Real.log n ^ (2 / 3 : ℝ) ≤ Real.log n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [Real.rpow_one] at this; linarith

theorem frequency {η : ℝ} (hη : 0 < η) (h : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n →
    η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ →
      BallsNormal.prob n d (fun X => ¬ Frequent h (d / n) ρ X) ≤ Real.exp (-(n : ℝ) ^ (3 / 4 - ε)) := by
  obtain ⟨C, κ, C0, k0, n₁, H⟩ := all_tail hη h
  set A : ℝ := 2 * (2 * h + 1) + 12 * h + C * (36 * h ^ 2) + 12 * h with hA
  have A0 : 0 ≤ A := by positivity
  have t1 : Tendsto (fun n : ℕ => A * (Real.log n ^ 2 / (n : ℝ) ^ (3 / 4 : ℝ)) + 1 / (n : ℝ) ^ ε) atTop (𝓝 0) := by
    have a := (log_pow_small 2 (s := 3 / 4) (by norm_num)).const_mul A
    have b : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ ε) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
    simpa using a.add b
  have t2 : Tendsto (fun n : ℕ => 6 * h * (Real.log n ^ 1 / (n : ℝ) ^ (1 : ℝ))) atTop (𝓝 0) := by
    simpa using (log_pow_small 1 (s := 1) one_pos).const_mul (6 * h : ℝ)
  have ev := ((width_facts.and (t1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num))).and
    (t2.eventually_lt_const (show (0 : ℝ) < min κ η from lt_min k0 hη))).and (eventually_ge_atTop (n₁ + 1))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 ev
  refine ⟨n₂, fun n d hn h1 h2 G _ ρ hρ => ?_⟩
  obtain ⟨⟨⟨⟨l1, K0, Kl⟩, a1⟩, a2⟩, a3⟩ := hn₂ n hn
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  by_cases ne : (tables n d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne
    unfold BallsNormal.prob; rw [ne]; simp [Real.exp_nonneg]
  set L := Real.log n
  have mr : ((2 * h * (width n + 1) : ℕ) : ℝ) ≤ 6 * h * L := by
    push_cast
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have a2' : 6 * h * L < min κ η * n := by
    rw [pow_one, Real.rpow_one, ← mul_div_assoc, div_lt_iff₀ nr] at a2; exact a2
  have m1 : ((2 * h * (width n + 1) : ℕ) : ℝ) ≤ κ * n := mr.trans (a2'.le.trans (by gcongr; exact min_le_left _ _))
  have m2 : 2 * h * (width n + 1) ≤ d := by
    have : ((2 * h * (width n + 1) : ℕ) : ℝ) ≤ d := mr.trans (a2'.le.trans (le_trans (by gcongr; exact min_le_right _ _) h1))
    exact_mod_cast this
  refine (H n d (width n) (by omega) n0 h1 h2 K0 m1 m2 ne G ρ hρ).trans ?_
  set m := 2 * h * (width n + 1)
  have L2 : L ≤ L ^ 2 := by nlinarith
  have e1 : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have : Real.exp (2 * L) = n * n := by rw [two_mul, Real.exp_add, Real.exp_log nr]
    rw [this]
    have : Real.exp 1 ≤ n := by rw [← Real.exp_log nr]; exact Real.exp_le_exp.2 l1
    nlinarith [Real.add_one_le_exp 1]
  have e2 : ((width n : ℝ) + 2) ≤ Real.exp (4 * L) := by linarith [Real.add_one_le_exp (4 * L)]
  have e3 : 2 * ((2 : ℝ) * h + 1) ≤ Real.exp (2 * (2 * h + 1) * L ^ 2) := by
    have := Real.add_one_le_exp (2 * (2 * h + 1) * L ^ 2)
    have q : (1 : ℝ) ≤ L ^ 2 := l1.trans L2
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have pw : ∀ {x y : ℝ} (k : ℕ), 0 ≤ x → x ≤ Real.exp y → x ^ k ≤ Real.exp (k * y) := fun k hx hy => by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hx hy k
  have f1 := pw (2 * h) (by positivity) e1
  have f2 := pw (2 * h) (by positivity) e2
  have f3 : ((n : ℝ) + 1) ^ m ≤ Real.exp (12 * h * L ^ 2) := (pw m (by positivity) e1).trans (Real.exp_le_exp.2 (by nlinarith))
  have f4 : Real.exp (C * (m : ℝ) ^ 2) ≤ Real.exp (C * (36 * h ^ 2) * L ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    calc C * (m : ℝ) ^ 2 ≤ C * (6 * h * L) ^ 2 := by gcongr
      _ = _ := by ring
  push_cast
  calc _ = (2 * ((2 : ℝ) * h + 1)) * ((n : ℝ) + 1) ^ (2 * h) * ((width n : ℝ) + 2) ^ (2 * h) * Real.exp (C * (m : ℝ) ^ 2) * ((n : ℝ) + 1) ^ m *
          Real.exp (-((n : ℝ) ^ (3 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ Real.exp (2 * (2 * h + 1) * L ^ 2) * Real.exp ((2 * h : ℕ) * (2 * L)) * Real.exp ((2 * h : ℕ) * (4 * L)) * Real.exp (C * (36 * h ^ 2) * L ^ 2) *
          Real.exp (12 * h * L ^ 2) * Real.exp (-((n : ℝ) ^ (3 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have b1 : (12 * h : ℝ) * L ≤ 12 * h * L ^ 2 := by gcongr
      have b2 : A * L ^ 2 + (n : ℝ) ^ (3 / 4 - ε) ≤ (n : ℝ) ^ (3 / 4 : ℝ) / 4 := by
        have c0 : (0 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
        rw [Real.rpow_sub nr]
        have := mul_le_mul_of_nonneg_right a1.le c0.le
        have e : (A * (L ^ 2 / (n : ℝ) ^ (3 / 4 : ℝ)) + 1 / (n : ℝ) ^ ε) * (n : ℝ) ^ (3 / 4 : ℝ) = A * L ^ 2 + (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ ε := by
          field_simp
        rw [e] at this; linarith
      push_cast
      rw [hA] at b2
      nlinarith

end BallsGroup
