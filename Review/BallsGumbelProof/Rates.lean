module

public import Review.BallsGumbelProof.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Limits in the order n -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology
open scoped Classical Nat

variable {sides : Finset Bool} {h : ℕ}

def cst (h : ℕ) : ℝ := (2 ^ h * h ! : ℝ)⁻¹
lemma cst_pos : 0 < cst h := by unfold cst; positivity

lemma number_ge (hs : sides.Nonempty) : ∀ᶠ n : ℕ in atTop, cst h * (n : ℝ) ^ h ≤ number sides h n := by
  filter_upwards [eventually_ge_atTop (2 * h)] with n hn
  have a := Nat.pow_le_choose (α := ℝ) h n
  have b : (n : ℝ) / 2 ≤ ((n + 1 - h : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (2 : ℝ) * h ≤ n := by exact_mod_cast hn
    linarith
  have c : ((n : ℝ) / 2) ^ h ≤ ((n + 1 - h : ℕ) : ℝ) ^ h := pow_le_pow_left₀ (by positivity) b h
  have s : (1 : ℝ) ≤ #sides := by exact_mod_cast hs.card_pos
  unfold number cst; push_cast
  calc _ = ((n : ℝ) / 2) ^ h / h ! := by rw [div_pow]; field_simp
    _ ≤ n.choose h := (div_le_div_of_nonneg_right c (by positivity)).trans (by exact_mod_cast a)
    _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) s

lemma number_le (n : ℕ) : (number sides h n : ℝ) ≤ 2 * (n : ℝ) ^ h := by
  have a : #sides ≤ 2 := card_le_univ sides
  have b := Nat.choose_le_pow n h
  exact_mod_cast Nat.mul_le_mul a b

lemma number_top (h0 : 0 < h) (hs : sides.Nonempty) : Tendsto (fun n : ℕ => (number sides h n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ (number_ge hs) (Tendsto.const_mul_atTop cst_pos ?_)
  exact (tendsto_pow_atTop h0.ne').comp tendsto_natCast_atTop_atTop

/-- The square root of the logarithm is smaller than every power. -/
lemma rad_small (h0 : 0 < h) (hs : sides.Nonempty) {s : ℝ} (s0 : 0 < s) :
    Tendsto (fun n : ℕ => rad (number sides h n) / (n : ℝ) ^ s) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (n : ℝ) ^ s) atTop atTop := (tendsto_rpow_atTop s0).comp tendsto_natCast_atTop_atTop
  have a : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ s) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop s0).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => (1 + 2 * Real.log 2) / (n : ℝ) ^ s + 2 * h * (Real.log n / (n : ℝ) ^ s)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop t).add (a.const_mul (2 * h : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
  · exact Eventually.of_forall fun n => by unfold rad; positivity
  · filter_upwards [eventually_gt_atTop 0, (number_top h0 hs).eventually_gt_atTop 1] with n hn hN
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have L := Real.log_pos hN
    have e : Real.log (number sides h n) ≤ Real.log 2 + h * Real.log n := by
      refine (Real.log_le_log (by linarith) (number_le n)).trans (le_of_eq ?_)
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    have q : rad (number sides h n) ≤ 1 + 2 * Real.log (number sides h n) := by
      unfold rad
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [show (1 + 2 * Real.log 2) / (n : ℝ) ^ s + 2 * h * (Real.log n / (n : ℝ) ^ s) =
      (1 + 2 * (Real.log 2 + h * Real.log n)) / (n : ℝ) ^ s by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma scale_small (h0 : 0 < h) (hs : sides.Nonempty) (C : ℝ) :
    Tendsto (fun n : ℕ => scale (number sides h n) * (C / Real.sqrt n)) atTop (𝓝 0) := by
  have a := rad_small (h := h) (sides := sides) h0 hs (s := 1 / 2) (by norm_num)
  have b : Tendsto (fun n : ℕ => shift (rad (number sides h n)) / Real.sqrt n) atTop (𝓝 0) :=
    (shift_top.comp (rad_top (number_top h0 hs))).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have c := (a.sub b).const_mul C
  rw [sub_zero, mul_zero] at c
  refine c.congr' ?_
  filter_upwards [(number_top h0 hs).eventually_gt_atTop 1] with n hN
  rw [scale_eq hN, ← Real.sqrt_eq_rpow]; ring

/-- The level b + x/b. -/
def level (sides : Finset Bool) (h : ℕ) (x : ℝ) (n : ℕ) : ℝ := scale (number sides h n) + x / scale (number sides h n)

lemma level_tail (h0 : 0 < h) (hs : sides.Nonempty) (x C : ℝ) :
    Tendsto (fun n : ℕ => (number sides h n : ℝ) * Q (level sides h x n + C / Real.sqrt n)) atTop (𝓝 (Real.exp (-x))) := by
  refine tail_limit (number_top h0 hs) ?_
  have := (scale_small h0 hs C).const_add x
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [(scale_top (number_top h0 hs)).eventually_gt_atTop 0] with n hn
  unfold level; field_simp; ring

lemma level_top (h0 : 0 < h) (hs : sides.Nonempty) (x : ℝ) : Tendsto (level sides h x) atTop atTop := by
  have s := scale_top (number_top h0 hs)
  exact s.atTop_add (tendsto_const_nhds.div_atTop s)

/-- exp(-u^2/2) at the level u. -/
def small (sides : Finset Bool) (h : ℕ) (x : ℝ) (n : ℕ) : ℝ := Real.exp (-(level sides h x n ^ 2 / 2))

lemma small_le (h0 : 0 < h) (hs : sides.Nonempty) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, small sides h x n ≤ C * (rad (number sides h n) / (n : ℝ) ^ h) := by
  have t : Tendsto (fun n : ℕ => scale (number sides h n) * (level sides h x n - scale (number sides h n))) atTop (𝓝 x) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(scale_top (number_top h0 hs)).eventually_gt_atTop 0] with n hn
    unfold level; field_simp; ring
  have d := density (number_top h0 hs) t
  refine ⟨(Real.exp (-x) + 1) * Real.sqrt (2 * Real.pi) / cst h, by have := cst_pos (h := h); positivity, ?_⟩
  filter_upwards [d.eventually_lt_const (lt_add_one _), number_ge hs, (number_top h0 hs).eventually_gt_atTop 1, eventually_gt_atTop 0,
    (rad_top (number_top h0 hs)).eventually_gt_atTop 0] with n a b c n0 r0
  have n0 : (0 : ℝ) < n := by exact_mod_cast n0
  have p : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have cp := cst_pos (h := h)
  rw [div_lt_iff₀ (by positivity)] at a
  have e : small sides h x n * (cst h * (n : ℝ) ^ h) ≤ (Real.exp (-x) + 1) * (Real.sqrt (2 * Real.pi) * rad (number sides h n)) := by
    refine le_trans ?_ a.le
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right b (Real.exp_pos _).le
  rw [show (Real.exp (-x) + 1) * Real.sqrt (2 * Real.pi) / cst h * (rad (number sides h n) / (n : ℝ) ^ h) =
    (Real.exp (-x) + 1) * (Real.sqrt (2 * Real.pi) * rad (number sides h n)) / (cst h * (n : ℝ) ^ h) by field_simp]
  rwa [le_div_iff₀ (by positivity)]

/-- The count times the probability for one extra index. -/
lemma extra_small (h0 : 0 < h) (hs : sides.Nonempty) (x : ℝ) (k : ℕ) {j : ℕ} (hj : j ≤ h) :
    Tendsto (fun n : ℕ => (number sides h n : ℝ) ^ k * (n : ℝ) ^ (h - j) * small sides h x n ^ ((k : ℝ) + 1 - j / h + 1 / (h : ℝ) ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := small_le h0 hs x
  have hr : (0 : ℝ) < h := by exact_mod_cast h0
  set e : ℝ := (k : ℝ) + 1 - j / h + 1 / (h : ℝ) ^ 2 with he
  have e0 : 0 < e := by
    have : (j : ℝ) / h ≤ 1 := by rw [div_le_one hr]; exact_mod_cast hj
    have : 0 < 1 / (h : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have s0 : 0 < 1 / (h * e) := by positivity
  have t := ((rad_small (h := h) (sides := sides) h0 hs s0).const_mul C).rpow_const (p := e) (Or.inr e0.le)
  have t2 := t.const_mul ((2 : ℝ) ^ k)
  rw [mul_zero, Real.zero_rpow e0.ne', mul_zero] at t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t2 ?_ ?_
  · exact Eventually.of_forall fun n => by unfold small; positivity
  · filter_upwards [hC, eventually_gt_atTop 0] with n a n0
    have n0 : (0 : ℝ) < n := by exact_mod_cast n0
    have r0 : 0 ≤ rad (number sides h n) := by unfold rad; positivity
    have b : small sides h x n ^ e ≤ (C * (rad (number sides h n) / (n : ℝ) ^ h)) ^ e := Real.rpow_le_rpow (Real.exp_pos _).le a e0.le
    have sn : 0 ≤ small sides h x n := (Real.exp_pos _).le
    have c : (number sides h n : ℝ) ^ k ≤ (2 * (n : ℝ) ^ h) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (number_le n) k
    calc _ ≤ (2 * (n : ℝ) ^ h) ^ k * (n : ℝ) ^ (h - j) * (C * (rad (number sides h n) / (n : ℝ) ^ h)) ^ e := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right c (by positivity)) b (Real.rpow_nonneg sn _) (by positivity)
      _ = 2 ^ k * (C * (rad (number sides h n) / (n : ℝ) ^ (1 / (h * e)))) ^ e := by
          have p1 : (C * (rad (number sides h n) / (n : ℝ) ^ h)) ^ e = (C * rad (number sides h n)) ^ e * ((n : ℝ) ^ h) ^ (-e) := by
            rw [← mul_div_assoc, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
          have p2 : (C * (rad (number sides h n) / (n : ℝ) ^ (1 / (h * e)))) ^ e = (C * rad (number sides h n)) ^ e * ((n : ℝ) ^ (1 / (h * e))) ^ (-e) := by
            rw [← mul_div_assoc, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
          have p3 : ((n : ℝ) ^ h) ^ k * (n : ℝ) ^ (h - j) * ((n : ℝ) ^ h) ^ (-e) = ((n : ℝ) ^ (1 / (h * e))) ^ (-e) := by
            rw [← pow_mul, ← Real.rpow_natCast (n : ℝ) (h * k), ← Real.rpow_natCast (n : ℝ) (h - j), ← Real.rpow_natCast (n : ℝ) h,
              ← Real.rpow_mul n0.le, ← Real.rpow_mul n0.le, ← Real.rpow_add n0, ← Real.rpow_add n0]
            congr 1
            have r1 : 1 / (h * e) * (-e) = -(1 / (h : ℝ)) := by have := e0.ne'; field_simp
            have r2 : (h : ℝ) * e = h * k + h - j + 1 / h := by rw [he]; field_simp
            rw [r1, Nat.cast_sub hj]; push_cast
            linarith
          rw [p1, p2, mul_pow, ← p3]; ring

/-- Almost all tuples are apart. -/
lemma apart_all (h0 : 0 < h) (hs : sides.Nonempty) (k : ℕ) :
    Tendsto (fun n : ℕ => (#(apart sides h n k) : ℝ) / (number sides h n : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    have : apart sides h n 0 = univ := filter_true_of_mem fun L _ i => i.elim0
    rw [this, card_univ, Fintype.card_fun]; simp
  | succ k ih =>
    set A : ℝ := h * (2 * 2 ^ (k * h)) / cst h with hA
    have t : Tendsto (fun n : ℕ => (#(apart sides h n k) : ℝ) / (number sides h n : ℝ) ^ k * (1 - A / n)) atTop (𝓝 1) := by
      simpa using ih.mul ((tendsto_const_nhds (x := A)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) |>.const_sub 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
    · filter_upwards [number_ge hs, eventually_gt_atTop 0, (number_top h0 hs).eventually_gt_atTop 0] with n a n0 N0
      have s := apart_step (sides := sides) (h := h) (k := k) n0
      have n0 : (0 : ℝ) < n := by exact_mod_cast n0
      have cp := cst_pos (h := h)
      have b : (h : ℝ) * (2 * (2 ^ (k * h) * (n : ℝ) ^ (h - 1))) ≤ A / n * number sides h n := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ A / n))
        rw [hA]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ (n : ℝ) m]
        field_simp
      rw [le_div_iff₀ (by positivity), pow_succ]
      calc _ = (#(apart sides h n k) : ℝ) * (number sides h n - A / n * number sides h n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ ≤ _ := s
    · exact Eventually.of_forall fun n => div_le_one_of_le₀ (by exact_mod_cast apart_le) (by positivity)

end BallsGumbel
