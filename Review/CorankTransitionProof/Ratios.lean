module

public import Review.CorankLowProof.Sizes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Orientation, one more column, and occupancy -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {r m n : ℕ}

theorem occupancy (x : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    1 - j * Real.exp (-(x / j : ℝ)) ≤ (j.factorial * Nat.stirlingSecond x j : ℝ) / j ^ x ∧
    (j.factorial * Nat.stirlingSecond x j : ℝ) / j ^ x ≤ 1 := by
  have j0 : (0:ℝ) < j := by exact_mod_cast hj
  have p : (0:ℝ) < (j:ℝ)^x := by positivity
  constructor
  · rw [le_div_iff₀ p]
    have o := onto_ge x j hj
    rw [onto_eq, Nat.cast_mul] at o
    refine le_trans (mul_le_mul_of_nonneg_right ?_ p.le) o
    have q : (0:ℝ) ≤ 1 - 1/j := by
      have : 1/(j:ℝ) ≤ 1 := by rw [div_le_one j0]; exact_mod_cast hj
      linarith
    have := pow_exp q le_rfl x
    have e : (1/(j:ℝ)*x) = x/j := by ring
    rw [e] at this
    have := mul_le_mul_of_nonneg_left this j0.le
    linarith
  · rw [div_le_one p]
    exact surj_le x j

/-- The words in which an exceptional letter occurs. -/
def ex (B : ℝ) (y : ℕ) : ℝ := (B+1)^y - B^y

theorem ex_succ {B : ℝ} (hB : 0 ≤ B) (y : ℕ) : (B+1) * ex B y ≤ ex B (y+1) := by
  unfold ex
  have : 0 ≤ B^y := by positivity
  rw [pow_succ, pow_succ]; nlinarith

theorem ex_add {B : ℝ} (hB : 0 ≤ B) (y : ℕ) : ∀ g, (B+1)^g * ex B y ≤ ex B (y+g)
  | 0 => by simp
  | g+1 => by
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ex_add hB y g) (by linarith)).trans (ex_succ hB (y+g))

theorem ex_pos {B : ℝ} (hB : 0 ≤ B) {y : ℕ} (hy : 1 ≤ y) : 0 < ex B y := by
  unfold ex
  exact sub_pos.2 (pow_lt_pow_left₀ (by linarith) hB (by omega))

theorem ex_back {B : ℝ} (hB : 0 ≤ B) (y : ℕ) : y * ex B (y+1) ≤ (y+1) * ((B+1) * ex B y) := by
  have key : B^(y+1) + (y+1) * B^y ≤ (B+1)^(y+1) := by
    induction y with
    | zero => simp
    | succ y ih =>
      have p : 0 ≤ B^y := by positivity
      have := mul_le_mul_of_nonneg_right ih (show 0 ≤ B + 1 by linarith)
      rw [pow_succ (B+1) (y+1)]
      push_cast
      rw [pow_succ B (y+1), pow_succ B y] at *
      have y0 : (0:ℝ) ≤ y := Nat.cast_nonneg y
      nlinarith [mul_nonneg y0 p]
  unfold ex
  have a : (B+1) * (B+1)^y = (B+1)^(y+1) := (pow_succ' _ _).symm
  have b : B * B^y = B^(y+1) := (pow_succ' _ _).symm
  nlinarith

section
variable (T : Hyp r m n)
include T

theorem surj_shift {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ 2*r) :
    (a.factorial * Nat.stirlingSecond n a : ℝ) ≤
      2 * (a:ℝ)^(n-m) * (a.factorial * Nat.stirlingSecond m a) := by
  calc (a.factorial * Nat.stirlingSecond n a : ℝ) ≤ (a:ℝ)^n := surj_le n a
    _ = (a:ℝ)^m * (a:ℝ)^(n-m) := by rw [← pow_add, Nat.add_sub_cancel' T.hmn]
    _ ≤ (2 * (a.factorial * Nat.stirlingSecond m a)) * (a:ℝ)^(n-m) :=
        mul_le_mul_of_nonneg_right (half_onto T h1 h2) (by positivity)
    _ = _ := by ring

theorem J_pos : 0 < J r m n := by
  have w := (W1_pos (m := m) (g := n-m) T.R16 T.B1000).trans_le (W1_le T)
  exact pos_of_mul_pos_right w (by positivity)

theorem H_pos : 0 < H r m n := by
  have w := (W2_pos (m := m) (g := n-m) T.R16 T.B1000).trans_le (W2_le T)
  exact pos_of_mul_pos_right w (by positivity)

theorem J_turn : J r n m / J r m n ≤ 2 * (2 * (r - 1) / (U r / 2 + 1)) ^ (n - m) := by
  have hr := T.hr
  have r1 := T.R16
  rw [div_le_iff₀ (J_pos T), J_eq hr, J_eq hr, U_half hr]
  set B : ℝ := 2^(r-2)
  have b0 : 0 < B := by positivity
  have s := surj_shift T (a := 2*(r-1)) (by omega) (by omega)
  have c1 : ((2*(r-1) : ℕ) : ℝ) = 2*((r:ℝ)-1) := by push_cast [show 1 ≤ r by omega]; ring
  rw [c1] at s
  have cj : cJ r n ≤ 2 * (2*((r:ℝ)-1))^(n-m) * cJ r m := by
    unfold cJ
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right s (by positivity)
  have e := ex_add b0.le m (n-m)
  rw [Nat.add_sub_cancel' T.hmn] at e
  have e' : ex B m ≤ ex B n / (B+1)^(n-m) := by rw [le_div_iff₀ (by positivity)]; linarith
  change cJ r n * ex B m ≤ _ * (cJ r m * ex B n)
  have p0 : 0 ≤ ex B m := (ex_pos b0.le T.mpos).le
  calc cJ r n * ex B m ≤ (2 * (2*((r:ℝ)-1))^(n-m) * cJ r m) * (ex B n / (B+1)^(n-m)) :=
        mul_le_mul cj e' p0 (mul_nonneg (mul_nonneg (by norm_num)
          (pow_nonneg (by linarith) _)) cJ_nonneg)
    _ = _ := by rw [div_pow]; ring

theorem H_turn : H r n m / H r m n ≤ 2 * ((r + 1) / (3 * U r / 4)) ^ (n - m) := by
  have hr := T.hr
  rw [div_le_iff₀ (H_pos T)]
  change cH r n * (3*U r/4)^m ≤ _ * (cH r m * (3*U r/4)^n)
  set D : ℝ := 3*U r/4 with hD
  have d0 : 0 < D := by rw [hD, U_three hr]; positivity
  have s := surj_shift T (a := r+1) (by omega) (by omega)
  have f0 : (0:ℝ) < (r+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have s' : (Nat.stirlingSecond n (r+1) : ℝ) ≤
      2 * ((r+1 : ℕ):ℝ)^(n-m) * Nat.stirlingSecond m (r+1) := by
    refine le_of_mul_le_mul_left ?_ f0
    linarith
  have ch : cH r n ≤ 2 * ((r:ℝ)+1)^(n-m) * cH r m := by
    unfold cH
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at s'
    have := mul_le_mul_of_nonneg_left s' (show (0:ℝ) ≤ 8 * (r+1).choose 4 by positivity)
    linarith
  have e : D^n = D^m * D^(n-m) := by rw [← pow_add, Nat.add_sub_cancel' T.hmn]
  calc cH r n * D^m ≤ (2 * ((r:ℝ)+1)^(n-m) * cH r m) * D^m :=
        mul_le_mul_of_nonneg_right ch (by positivity)
    _ = _ := by
        have e2 : (((r:ℝ)+1)/D)^(n-m) * D^(n-m) = ((r:ℝ)+1)^(n-m) := by
          rw [← mul_pow, div_mul_cancel₀ _ d0.ne']
        rw [e, ← e2]; ring

end

theorem stirling_pos {x : ℕ} : ∀ {j : ℕ}, 1 ≤ j → j ≤ x → 0 < Nat.stirlingSecond x j := by
  induction x with
  | zero => intro j h1 h2; omega
  | succ x ih =>
    intro j h1 h2
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.stirlingSecond_succ_succ]
    rcases Nat.lt_or_ge x (j+1) with h | h
    · obtain rfl : j = x := by omega
      rw [Nat.stirlingSecond_self]; omega
    · have := ih h1 h
      positivity

theorem one_column (hr : 3 ≤ r) (hm : 2 * (r - 1) ≤ m) (hn : 1 ≤ n) :
    let factor := (H r m (n + 1) / J r m (n + 1)) / (H r m n / J r m n)
    3 * U r / 4 / (U r / 2 + 1) * (n / (n + 1)) ≤ factor ∧
      factor ≤ 3 * U r / 4 / (U r / 2 + 1) := by
  intro factor
  have u0 : 0 < U r := by unfold U; positivity
  have c1 : 0 < cJ r m := by
    have := stirling_pos (x := m) (j := 2*(r-1)) (by omega) hm
    unfold cJ; positivity
  have c2 : 0 < cH r m := by
    have := stirling_pos (x := m) (j := r+1) (by omega) (by omega)
    have := Nat.choose_pos (show 4 ≤ r+1 by omega)
    unfold cH; positivity
  have b0 : (0:ℝ) ≤ U r / 2 := by positivity
  have e0 := ex_pos b0 hn
  have e1 := ex_pos b0 (show 1 ≤ n+1 by omega)
  have s := ex_succ b0 n
  have k := ex_back b0 n
  set D : ℝ := 3 * U r / 4 with hD
  have d0 : 0 < D := by positivity
  have f : factor = D * (ex (U r / 2) n / ex (U r / 2) (n+1)) := by
    change (cH r m * D^(n+1) / (cJ r m * ex (U r/2) (n+1))) / (cH r m * D^n / (cJ r m * ex (U r/2) n)) = _
    rw [pow_succ]
    field_simp
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [f, div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_one_div D (U r/2+1)]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ d0.le
    rw [div_div, div_le_div_iff₀ (by positivity) e1]
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ d0.le
    rw [div_le_div_iff₀ e1 (by positivity)]
    linarith

end CorankLow
