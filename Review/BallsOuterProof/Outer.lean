module

public import Review.BallsFiniteSearchProof.Final
public import Review.RegularBalls.Solution
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The size of the largest ball outside the middle range of degrees -/

noncomputable section
namespace BallsFin
open Finset BallsMove
open scoped Classical

lemma central_lo (d : ℕ) (hd : 1 ≤ d) : 16 ^ d ≤ d.centralBinom ^ 2 * (4 * d) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have s := Nat.succ_mul_centralBinom_succ d
    have hp : 0 < (d + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hp
    calc (d + 1) ^ 2 * 16 ^ (d + 1) = 16 * (d + 1) ^ 2 * 16 ^ d := by ring
      _ ≤ 16 * (d + 1) ^ 2 * (d.centralBinom ^ 2 * (4 * d)) := Nat.mul_le_mul_left _ ih
      _ ≤ (2 * (2 * d + 1) * d.centralBinom) ^ 2 * (4 * (d + 1)) := by
        have : 16 * (d + 1) ^ 2 * (4 * d) ≤ (2 * (2 * d + 1)) ^ 2 * (4 * (d + 1)) := by nlinarith
        calc _ = d.centralBinom ^ 2 * (16 * (d + 1) ^ 2 * (4 * d)) := by ring
          _ ≤ d.centralBinom ^ 2 * ((2 * (2 * d + 1)) ^ 2 * (4 * (d + 1))) :=
            Nat.mul_le_mul_left _ this
          _ = _ := by ring
      _ = _ := by rw [← s]; ring

lemma central_hi (d : ℕ) : d.centralBinom ^ 2 * (3 * d + 1) ≤ 16 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have s := Nat.succ_mul_centralBinom_succ d
    have hp : 0 < (d + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hp
    calc (d + 1) ^ 2 * ((d + 1).centralBinom ^ 2 * (3 * (d + 1) + 1))
        = (2 * (2 * d + 1) * d.centralBinom) ^ 2 * (3 * (d + 1) + 1) := by rw [← s]; ring
      _ ≤ 16 * (d + 1) ^ 2 * (d.centralBinom ^ 2 * (3 * d + 1)) := by
        have : (2 * (2 * d + 1)) ^ 2 * (3 * (d + 1) + 1) ≤ 16 * (d + 1) ^ 2 * (3 * d + 1) := by
          nlinarith
        calc _ = d.centralBinom ^ 2 * ((2 * (2 * d + 1)) ^ 2 * (3 * (d + 1) + 1)) := by ring
          _ ≤ d.centralBinom ^ 2 * (16 * (d + 1) ^ 2 * (3 * d + 1)) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      _ ≤ 16 * (d + 1) ^ 2 * 16 ^ d := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The right side of (8). -/
def bound (n d : ℕ) : ℝ := n * (n - d) / (2 * d ^ 2) * (((2 * d).choose d : ℝ) - 1) ^ 2

lemma top_upper {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : (top n d : ℝ) ≤ bound n d := by
  obtain ⟨X, hX, hm⟩ := top_mem hd hn
  have h : 2 * d ^ 2 * #(changes X d) ≤ Fintype.card (Fin n) * (Fintype.card (Fin n) - d) *
      (Nat.choose (2 * d) d - 1) ^ 2 :=
    FiniteMath.Verification.RegularBalls.radius_one X d hd hX
  rw [hm, Fintype.card_fin] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  have c1 : 1 ≤ (2 * d).choose d := Nat.choose_pos (by omega)
  push_cast [Nat.cast_sub hn, Nat.cast_sub c1] at h'
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold bound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma top_blocks {n d : ℕ} (hd : 0 < d) (k m : ℕ) (hn : n = k * d + m)
    (hm : m = 0 ∨ d ≤ m) : (k * (k - 1) / 2 : ℝ) * BallsStab.H d ^ 2 ≤ top n d := by
  have : ∃ Y : Board (Fin m), Regular Y d := by
    rcases hm with rfl | hm
    · exact ⟨fun i _ => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · exact cyclic m hd hm
  obtain ⟨Y, hY⟩ := this
  obtain ⟨W, w1, -, w3⟩ := build m Y hY k
  subst hn
  have ge := top_ge w1
  rw [w3] at ge
  have g := (Nat.cast_le (α := ℝ)).mpr (le_trans (by unfold val; omega :
    k.choose 2 * Hn d ^ 2 ≤ val d k Y) ge)
  push_cast at g
  rwa [Nat.cast_choose_two, Hn_cast] at g

/-- (8) is sharp up to the factor 1 - 4d/n. -/
theorem sharp {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : (1 - 4 * d / n) * bound n d ≤ top n d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : (d : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e : (1 - 4 * d / n) * bound n d =
      (n - 4 * d) * (n - d) / (2 * d ^ 2) * BallsStab.H d ^ 2 := by
    unfold bound BallsStab.H; field_simp
  rw [e]
  have h1 : 1 ≤ n / d := (Nat.one_le_div_iff hd).mpr hn
  have dm := Nat.div_add_mod n d
  have rl := Nat.mod_lt n hd
  obtain ⟨k, hk⟩ : ∃ k, n / d = k + 1 := ⟨n / d - 1, by omega⟩
  rw [hk] at dm
  have key := top_blocks (n := n) hd k (d + n % d) (by nlinarith) (Or.inr (by omega))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) key
  rw [div_le_div_iff₀ (by positivity) two_pos]
  have dm' : (d : ℝ) * (k + 1) + (n % d : ℕ) = n := by exact_mod_cast dm
  set r : ℝ := ((n % d : ℕ) : ℝ) with hr
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have r1 : r ≤ d := by rw [hr]; exact_mod_cast rl.le
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have t1 : 0 ≤ (k : ℝ) * d * (d - r) := mul_nonneg (by positivity) (by linarith)
  have t2 : 0 ≤ r * (3 * d - r) := mul_nonneg r0 (by linarith)
  rw [← dm']
  nlinarith

theorem outer {n d : ℕ} (hd : 0 < d) (hn : 3 * d ≤ n ∨ n = 2 * d) :
    1 / 256 * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (4 * d * Real.log 2)) ≤ top n d ∧
      (top n d : ℝ) ≤ 1 / 6 * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (4 * d * Real.log 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : d ≤ n := by omega
  have ex : Real.exp (4 * d * Real.log 2) = 16 ^ d := by
    rw [show 4 * (d : ℝ) * Real.log 2 = (4 * d : ℕ) * Real.log 2 by push_cast; ring,
      ← Real.log_pow, Real.exp_log (by positivity), pow_mul]; norm_num
  have lo : (16 : ℝ) ^ d ≤ ((2 * d).choose d : ℝ) ^ 2 * (4 * d) := by
    exact_mod_cast central_lo d hd
  have hi : ((2 * d).choose d : ℝ) ^ 2 * (3 * d + 1) ≤ 16 ^ d := by exact_mod_cast central_hi d
  have hH := BallsStab.H_pos hd
  have b2 : (2 : ℝ) ≤ (2 * d).choose d := by
    have : 2 ≤ d.centralBinom := Nat.two_le_centralBinom d hd
    exact_mod_cast this
  rw [ex]
  constructor
  · have hh : (16 : ℝ) ^ d ≤ 16 * d * BallsStab.H d ^ 2 := by
      have : ((2 * d).choose d : ℝ) ^ 2 ≤ 4 * BallsStab.H d ^ 2 := by unfold BallsStab.H; nlinarith
      nlinarith
    have main : (n : ℝ) ^ 2 / (16 * d ^ 2) * BallsStab.H d ^ 2 ≤ top n d := by
      rcases hn with hn | hn
      · have h1 : 3 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hn
        have dm := Nat.div_add_mod n d
        have rl := Nat.mod_lt n hd
        obtain ⟨k, hk⟩ : ∃ k, n / d = k + 1 := ⟨n / d - 1, by omega⟩
        rw [hk] at dm
        have k2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        have key := top_blocks (n := n) hd k (d + n % d) (by nlinarith) (Or.inr (by omega))
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) key
        have nl : (n : ℝ) ≤ d * (2 * k) := by
          have : n ≤ d * (2 * k) := by nlinarith
          exact_mod_cast this
        rw [div_le_iff₀ (by positivity)]
        have : (n : ℝ) ^ 2 ≤ (d * (2 * k)) ^ 2 := pow_le_pow_left₀ (by positivity) nl 2
        have : (k : ℝ) ^ 2 ≤ 2 * (k * (k - 1)) := by nlinarith
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * d ^ 2)
        nlinarith
      · have key := top_blocks (n := n) hd 2 0 (by omega) (Or.inl rfl)
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) key
        rw [hn, div_le_iff₀ (by positivity)]
        push_cast; nlinarith [sq_nonneg (d : ℝ)]
    refine le_trans ?_ main
    have : (n : ℝ) ^ 2 / d ^ 3 * 16 ^ d ≤ (n : ℝ) ^ 2 / d ^ 3 * (16 * d * BallsStab.H d ^ 2) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    have e : (n : ℝ) ^ 2 / d ^ 3 * (16 * d * BallsStab.H d ^ 2) =
        256 * ((n : ℝ) ^ 2 / (16 * d ^ 2) * BallsStab.H d ^ 2) := by field_simp; ring
    linarith
  · refine (top_upper hd hdn).trans ?_
    unfold bound
    have h1 : (n : ℝ) * (n - d) / (2 * d ^ 2) ≤ n ^ 2 / (2 * d ^ 2) := by gcongr; nlinarith
    have h2 : (((2 * d).choose d : ℝ) - 1) ^ 2 ≤ 16 ^ d / (3 * d) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    refine (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

theorem half_exact {d : ℕ} (hd : 0 < d) : (top (2 * d) d : ℝ) = (((2 * d).choose d : ℝ) - 1) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine le_antisymm ((top_upper hd (by omega)).trans (le_of_eq ?_))
    (le_trans (le_of_eq ?_) (top_blocks hd 2 0 (by omega) (Or.inl rfl)))
  · unfold bound; push_cast; field_simp; ring
  · unfold BallsStab.H; push_cast; ring

end BallsFin
