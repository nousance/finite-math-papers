module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The arithmetic of the three cases -/

noncomputable section
namespace MarginGood

lemma two_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

lemma pow_two_exp (a : ℕ) : (2 : ℝ) ^ a ≤ Real.exp a := by
  calc (2 : ℝ) ^ a ≤ Real.exp 1 ^ a := by gcongr; exact two_le_e
    _ = _ := by rw [← Real.exp_natCast_mul, mul_one]

lemma big_power {g : ℝ} {m n k r L : ℕ} (hL : 5 ≤ L) (hg : (2 : ℝ) ^ (r * L) ≤ g) (hmn : m ≤ n) :
    Real.exp (3 * r * (n - m)) ≤ g ^ (n - m) := by
  have h1 : Real.exp (3 : ℝ) ≤ 2 ^ L := by
    calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ 2.72 ^ 3 := by gcongr; linarith [Real.exp_one_lt_d9]
      _ ≤ (2 : ℝ) ^ 5 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  calc _ = (Real.exp 3 ^ r) ^ (n - m) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Nat.cast_sub hmn]; congr 1; ring
    _ ≤ ((2 ^ L) ^ r) ^ (n - m) := by gcongr
    _ = (2 ^ (r * L)) ^ (n - m) := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ _ := by gcongr

lemma num1 {g ρ : ℝ} {m n k r L M : ℕ} (hL : 5 ≤ L) (hg : (2 : ℝ) ^ (r * L) ≤ g) (hmn : m ≤ n) (hr : 1 ≤ r)
    (hrk : r ≤ k) (hk : (k : ℝ) ≤ ρ) (hM : M ≤ m) :
    Real.exp (-(3 * m * ρ)) * 2 ^ (M - (r + 1)) / g ^ (n - m + k) ≤ Real.exp (-(n * r)) := by
  have g1 : 1 ≤ g := (one_le_pow₀ (by norm_num)).trans hg
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rk : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have t : (2 : ℝ) ^ (M - (r + 1)) ≤ Real.exp m := by
    refine (pow_two_exp _).trans (Real.exp_le_exp.2 ?_)
    exact_mod_cast (by omega : M - (r + 1) ≤ m)
  have mk : (m : ℝ) * 1 ≤ m * k := by gcongr; linarith
  have mρ : (m : ℝ) * k ≤ m * ρ := by gcongr
  rw [div_le_iff₀ (by positivity)]
  by_cases h : n ≤ 2 * m
  · have h' : (n : ℝ) ≤ 2 * m := by exact_mod_cast h
    have nr : (n : ℝ) * r ≤ 2 * m * k := by gcongr
    calc _ ≤ Real.exp (-(3 * m * ρ)) * Real.exp m := by gcongr
      _ = Real.exp (-(3 * m * ρ) + m) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(n * r)) * 1 := by rw [mul_one]; apply Real.exp_le_exp.2; nlinarith
      _ ≤ _ := by gcongr; exact one_le_pow₀ g1
  · have h' : 2 * (m : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
    have b := big_power (k := k) hL hg hmn
    have nr : (n : ℝ) * 1 ≤ n * r := by gcongr
    have mr : 2 * (m : ℝ) * r ≤ n * r := by gcongr
    calc _ ≤ 1 * Real.exp m := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith)
      _ ≤ Real.exp (-(n * r)) * Real.exp (3 * r * (n - m)) := by
          rw [one_mul, ← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
      _ ≤ Real.exp (-(n * r)) * g ^ (n - m) := by gcongr
      _ ≤ _ := by gcongr; omega

lemma num2 {δ H : ℝ} {m n k r D : ℕ} (hmn : m ≤ n) (hkm : k ≤ m) (hrk : r ≤ k) (hH : 0 ≤ H) (hδ : 0 ≤ 1 - 2 * δ)
    (hD : (1 - 2 * δ) * m * H ≤ D * Real.log 2) :
    1 / ((2 : ℝ) ^ D) ^ (n - m + k) ≤ Real.exp (-((1 - 2 * δ) * n * r * H)) := by
  have rk : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have km : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have e : (2 : ℝ) ^ D = Real.exp (D * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [e, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.2
  push_cast [Nat.cast_sub hmn]
  apply neg_le_neg
  have a : (n : ℝ) * r ≤ m * (n - m + k) := by
    have : (n : ℝ) * r ≤ n * k := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 mn) (sub_nonneg.2 km)]
  calc (1 - 2 * δ) * n * r * H = ((1 - 2 * δ) * H) * (n * r) := by ring
    _ ≤ ((1 - 2 * δ) * H) * (m * (n - m + k)) := by gcongr
    _ = ((n : ℝ) - m + k) * ((1 - 2 * δ) * m * H) := by ring
    _ ≤ _ := by
        have : (0 : ℝ) ≤ n - m + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        gcongr

lemma num3 {g : ℝ} {m n k r L h b : ℕ} (hL : 12 ≤ L) (hg : (2 : ℝ) ^ (r * L) ≤ g) (hg' : g ≤ Real.exp m)
    (hmn : m ≤ n) (hrk : r ≤ k) (hh : 4 ≤ h) (hb : 4 * b ≤ h) (hLh : 24 * m ≤ L * h) :
    g ^ r * ((2 ^ L * 2 ^ h * (4 ^ (h - b) * (2 ^ L) ^ b)) / (2 ^ L) ^ h) ^ r / g ^ (n - m + k) ≤
      Real.exp (-(n * r)) := by
  have g1 : 1 ≤ g := (one_le_pow₀ (by norm_num)).trans hg
  have g0 : 0 < g := by linarith
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  set Y : ℝ := (2 ^ L * 2 ^ h * (4 ^ (h - b) * (2 ^ L) ^ b)) / (2 ^ L) ^ h with hY
  have Y0 : 0 ≤ Y := by positivity
  have Y1 : Y ≤ Real.exp (-(3 * m)) := by
    have top : (2 : ℝ) ^ L * 2 ^ h * (4 ^ (h - b) * (2 ^ L) ^ b) = 2 ^ (L + h + (2 * (h - b) + L * b)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    obtain ⟨x, hx⟩ : ∃ x, x = L * h - (L + h + (2 * (h - b) + L * b)) := ⟨_, rfl⟩
    have a1 : 4 * L ≤ L * h := by rw [mul_comm 4 L]; exact Nat.mul_le_mul_left _ hh
    have a2 : 12 * h ≤ L * h := Nat.mul_le_mul_right _ hL
    have a3 : 4 * (L * b) ≤ L * h := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hb
    have hx1 : L * h = x + (L + h + (2 * (h - b) + L * b)) := by omega
    have hx2 : 6 * m ≤ x := by omega
    have e : Y = 1 / 2 ^ x := by
      rw [hY, top, ← pow_mul, hx1, pow_add (2 : ℝ) x]; field_simp
    rw [e, Real.exp_neg, one_div]
    gcongr
    have two : Real.exp 1 ≤ 2 ^ 2 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (3 * m) = Real.exp 1 ^ (3 * m) := by rw [← Real.exp_natCast_mul]; push_cast; rw [mul_one]
      _ ≤ (2 ^ 2) ^ (3 * m) := by gcongr
      _ = 2 ^ (6 * m) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := by gcongr; norm_num
  rw [div_le_iff₀ (by positivity)]
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  by_cases h : n ≤ 2 * m
  · have h' : (n : ℝ) ≤ 2 * m := by exact_mod_cast h
    have nr : (n : ℝ) * r ≤ 2 * m * r := by gcongr
    calc _ ≤ Real.exp m ^ r * Real.exp (-(3 * m)) ^ r := by gcongr
      _ = Real.exp (r * m + r * (-(3 * m))) := by rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
      _ ≤ Real.exp (-(n * r)) * 1 := by rw [mul_one]; apply Real.exp_le_exp.2; nlinarith
      _ ≤ _ := by gcongr; exact one_le_pow₀ g1
  · have h' : 2 * (m : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
    have b := big_power (k := k) (by omega) hg hmn
    have mr : 2 * (m : ℝ) * r ≤ n * r := by gcongr
    have Y2 : Y ≤ 1 := Y1.trans (Real.exp_le_one_iff.2 (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have nr : (0 : ℝ) ≤ n * r := by positivity
    calc _ ≤ g ^ k * 1 := by gcongr; exact pow_le_one₀ Y0 Y2
      _ ≤ g ^ k * (Real.exp (-(n * r)) * Real.exp (3 * r * (n - m))) := by
          gcongr
          rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
      _ ≤ g ^ k * (Real.exp (-(n * r)) * g ^ (n - m)) := by gcongr
      _ = _ := by rw [pow_add]; ring

end MarginGood
