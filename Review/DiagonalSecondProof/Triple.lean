module

public import Review.DiagonalSecondProof.Fine

@[expose] public section

/-! # The sums with three entries of B are of size s^5 -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

theorem Ksum1 (h : Ok A x) (e : ℝ) (v : x.V → x.V → x.V → PowerSeries ℝ) (hv : ∀ i j l, x.N (v i j l) ≤ e * x.s ^ 2) :
    x.N (∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * v i j l)) ≤ 4 * CC A ^ 2 * e := by
  have := Ksum h 1 1 e v hv
  simp only [ty11' h] at this
  exact this.trans (le_of_eq (by rw [abs_one]; ring))

theorem Qsum1 (h : Ok A x) (e : ℝ) (v : x.V → x.V → x.V → x.V → PowerSeries ℝ) (hv : ∀ i j l t, x.N (v i j l t) ≤ e * x.s ^ 2) :
    x.N (∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * v i j l t))) ≤ 4 * CC A ^ 3 * e := by
  have := Qsum h 1 1 e v hv
  simp only [ty11' h] at this
  exact this.trans (le_of_eq (by rw [abs_one]; ring))

/-- GG as an unweighted sum. -/
theorem GG11 (h : Ok A x) (j l : x.V) (f : PowerSeries ℝ) : GG x 1 1 j l * f = ∑ i, x.B i j * (x.B i l * (x.B i j * f)) := by
  rw [GG, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc (x.B i j), ty11' h]; ring

theorem KM_le (A : ℝ) (q r : ℕ) (hq : 2 ≤ q + r) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (KM x q r - KQ x q r) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A (q + (r + 1))
  obtain ⟨c2, c20, h2⟩ := GGsum A
  obtain ⟨c3, c30, h3⟩ := size A (q + 1 + r)
  refine ⟨(q + 1 : ℕ) * (c2 * c1) + (r + 1 : ℕ) * (c2 * c3), by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x
  have e : KM x q r - KQ x q r = ((q + 1 : ℕ) : PowerSeries ℝ) * (∑ j, ∑ l, GG x 1 1 j l * x.M (single j q + single l (r + 1))) +
      ((r + 1 : ℕ) : PowerSeries ℝ) * (∑ l, ∑ j, GG x 1 1 l j * x.M (single j (q + 1) + single l r)) := by
    have e1 : ∑ j, ∑ l, GG x 1 1 j l * x.M (single j q + single l (r + 1)) =
        ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (x.B i j * x.M (single j q + single l (r + 1)))) := by
      simp only [GG11 h]
      rw [sum_comm (γ := x.V)]
      rw [sum_congr rfl fun j _ => sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    have e2 : ∑ l, ∑ j, GG x 1 1 l j * x.M (single j (q + 1) + single l r) =
        ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (x.B i l * x.M (single j (q + 1) + single l r))) := by
      simp only [GG11 h]
      rw [sum_congr rfl fun j _ => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    rw [e1, e2, KM, KQ]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    have rr := rec2g h j l i q r
    rw [show (single i 1 + single j (q + 1) + single l (r + 1) : x.V →₀ ℕ) = single j (q + 1) + single l (r + 1) + single i 1 by abel, rr]
    simp only [← mul_sum]; ring
  rw [e, ← E_add]
  have p1 : x.s ^ (2 * ((q + (r + 1) + 1) / 2)) ≤ x.s ^ 4 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  have p2 : x.s ^ (2 * ((q + 1 + r + 1) / 2)) ≤ x.s ^ 4 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  refine (N_add x _ _).trans (add_le_add (natm x _ (h2 x h 1 1 (c1 * x.s ^ 4 * x.Y) _ fun j l => ?_) |>.trans (le_of_eq ?_))
    (natm x _ (h2 x h 1 1 (c3 * x.s ^ 4 * x.Y) _ fun l j => ?_) |>.trans (le_of_eq ?_)))
  · exact ((h1 x h _ (dg2 _ _ _ _)).1).trans (by gcongr)
  · rw [E11, abs_one]; ring
  · exact ((h3 x h _ (dg2 _ _ _ _)).1).trans (by gcongr)
  · rw [E11, abs_one]; ring

theorem KQ_high (A : ℝ) (q r : ℕ) (hq : 3 ≤ q + r) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (KQ x q r) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A (q + 1 + (r + 1) + 2)
  refine ⟨2 * |CC A| ^ 3 * c1, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1
  have p1 : x.s ^ (2 * ((q + 1 + (r + 1) + 2 + 1) / 2)) ≤ x.s ^ 8 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  refine (Qsum1 h (c1 * x.s ^ 6 * x.Y) _ fun i j l t => ((h1 x h _ (dg3 _ _ _ _ _ _)).2 t).trans ?_).trans
    ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
  · calc _ ≤ c1 * x.s ^ 8 * x.Y := by gcongr
      _ = _ := by ring
  · rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring

theorem N_nm (x : Ctx) (k : ℕ) (f : PowerSeries ℝ) : x.N ((k : PowerSeries ℝ) * f) = k * x.N f := N_nat x k f

theorem mul3 (x : Ctx) (f g p : PowerSeries ℝ) : x.N (f * g * p) ≤ x.N f * x.N g * x.N p :=
  (N_mul x _ _).trans (mul_le_mul_of_nonneg_right (N_mul x _ _) (N0 x _))

theorem KQ11 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (KQ x 1 1) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := U222 A
  obtain ⟨c2, c20, h2⟩ := RS A
  refine ⟨2 * |CC A| ^ 3 * c1 + 12 * |CC A| ^ 3 * c2, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1
  -- the terms with c vanish
  have k3 : ∀ (i : x.V) (g : x.V → PowerSeries ℝ), ∑ j, x.B i j * (x.c j * g j) = ∑ j, (x.B i j * x.c j) * g j := fun i g =>
    sum_congr rfl fun j _ => by ring
  have z1 : ∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * (x.c j * (x.c l * x.c t + 2 * (x.B l t * x.B l t)) * x.F))) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have : ∀ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * (x.c j * (x.c l * x.c t + 2 * (x.B l t * x.B l t)) * x.F))) =
        (x.B i j * x.c j) * ∑ l, ∑ t, x.B i l * (x.B i t * ((x.c l * x.c t + 2 * (x.B l t * x.B l t)) * x.F)) := fun j => by
      simp only [mul_sum]; exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
    simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]
  have z2 : ∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * (2 * (x.c t * (x.B j l * x.B j l)) * x.F))) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
    have : ∀ t, x.B i j * (x.B i l * (x.B i t * (2 * (x.c t * (x.B j l * x.B j l)) * x.F))) =
        (x.B i t * x.c t) * (x.B i j * x.B i l * (2 * (x.B j l * x.B j l) * x.F)) := fun t => by ring
    simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]
  have z3 : ∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * (2 * (x.c l * (x.B j t * x.B j t)) * x.F))) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have : ∀ l, x.B i j * (x.B i l * (x.B i t * (2 * (x.c l * (x.B j t * x.B j t)) * x.F))) =
        (x.B i l * x.c l) * (x.B i j * x.B i t * (2 * (x.B j t * x.B j t) * x.F)) := fun t => by ring
    simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]
  have e : KQ x 1 1 = ∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * (x.U (single j 2 + single l 2 + single t 2) t - l6 x j l t * x.F))) +
      ∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * (((8 : ℕ) : PowerSeries ℝ) * (x.B j l * x.B l t * x.B j t) * x.F))) := by
    rw [← add_zero (∑ i, ∑ j, ∑ l, ∑ t, _ + _), ← z1, ← add_zero (_ + ∑ i, ∑ j, ∑ l, ∑ t, _), ← z2, ← add_zero (_ + _ + ∑ i, ∑ j, ∑ l, ∑ t, _), ← z3, KQ]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun t _ => ?_
    rw [l6]; push_cast; ring
  rw [e, ← E_add]
  refine (N_add x _ _).trans (add_le_add ?_ ?_)
  · refine (Qsum1 h (c1 * x.s ^ 6 * x.Y) _ fun i j l t => (h1 x h j l t).trans (le_of_eq (by ring))).trans
      ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
    rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring
  · set b : x.V → x.V → ℝ := fun i j => x.N (x.B i j) with hb
    set r : x.V → x.V → ℝ := fun i j => x.N (Rem x 1 i j) with hr
    have b0 : ∀ i j, 0 ≤ b i j := fun i j => N0 x _
    have r0 : ∀ i j, 0 ≤ r i j := fun i j => N0 x _
    have q1 : x.N (∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * (((8 : ℕ) : PowerSeries ℝ) * (x.B j l * x.B l t * x.B j t) * x.F)))) ≤
        ∑ i, ∑ j, ∑ l, ∑ t, 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (b i j * b i l * b i t * (r j l + r l t + r j t)) := by
      refine (N_sum x _ _).trans (sum_le_sum fun i _ => (N_sum x _ _).trans (sum_le_sum fun j _ => (N_sum x _ _).trans (sum_le_sum fun l _ =>
        (N_sum x _ _).trans (sum_le_sum fun t _ => ?_))))
      have t3 := (mul3 x (x.B j l) (x.B l t) (x.B j t)).trans (three h j l t)
      have t4 := N_mul_le x (natm x 8 t3) (le_refl x.Y)
      have t5 := N_mul_le x (le_refl (x.N (x.B i j))) (N_mul_le x (le_refl (x.N (x.B i l))) (N_mul_le x (le_refl (x.N (x.B i t))) t4))
      refine t5.trans (le_of_eq ?_)
      simp only [hb, hr]; push_cast; ring
    refine q1.trans ?_
    simp only [← mul_sum]
    have row : ∀ i, ∑ t, b i t ≤ CC A := fun i => B_row h i
    have s1 : ∑ i, ∑ j, ∑ l, ∑ t, b i j * b i l * b i t * r j l ≤ CC A * (c2 * x.s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 x h).1 (by linarith))
      simp only [mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
      have : ∀ t, b i j * b i l * b i t * r j l = b i t * (b i j * b i l * r j l) := fun t => by ring
      simp only [this]; rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row i) (by have := b0 i j; have := b0 i l; have := r0 j l; positivity)
    have s2 : ∑ i, ∑ j, ∑ l, ∑ t, b i j * b i l * b i t * r l t ≤ CC A * (c2 * x.s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 x h).1 (by linarith))
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have : ∀ j, ∑ l, ∑ t, b i j * b i l * b i t * r l t = b i j * ∑ l, ∑ t, b i l * b i t * r l t := fun j => by
        simp only [mul_sum]; exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
      simp only [this]; rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row i) (sum_nonneg fun l _ => sum_nonneg fun t _ => by
        have := b0 i l; have := b0 i t; have := r0 l t; positivity)
    have s3 : ∑ i, ∑ j, ∑ l, ∑ t, b i j * b i l * b i t * r j t ≤ CC A * (c2 * x.s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 x h).1 (by linarith))
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      have : ∀ l, ∑ j, ∑ t, b i j * b i l * b i t * r j t = b i l * ∑ j, ∑ t, b i j * b i t * r j t := fun l => by
        simp only [mul_sum]; exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring
      simp only [this]; rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row i) (sum_nonneg fun l _ => sum_nonneg fun t _ => by
        have := b0 i l; have := b0 i t; have := r0 l t; positivity)
    simp only [mul_add, sum_add_distrib] at s1 s2 s3 ⊢
    rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]
    have w0 : 0 ≤ 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) := by positivity
    calc _ ≤ 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (CC A * (c2 * x.s)) + 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (CC A * (c2 * x.s)) +
          8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (CC A * (c2 * x.s)) := by gcongr
      _ = _ := by ring

theorem XK_high (A : ℝ) (p q : ℕ) (hq : 5 ≤ p + q) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (XK x p q) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A (p + q + 2)
  refine ⟨2 * |CC A| ^ 2 * c1, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1
  have p1 : x.s ^ (2 * ((p + q + 2 + 1) / 2)) ≤ x.s ^ 8 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  refine (Ksum1 h (c1 * x.s ^ 6 * x.Y) _ fun i j l => ((h1 x h _ (dg3 _ _ _ _ _ _)).2 l).trans ?_).trans
    ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
  · calc _ ≤ c1 * x.s ^ 8 * x.Y := by gcongr
      _ = _ := by ring
  · rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring

/-- U in terms of M, two steps. -/
theorem XK1_eq (h : Ok A x) (q : ℕ) : XK x 1 (q + 1) = KM x q 1 - KM x q 2 +
    ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * x.U (single i 1 + single j (q + 1) + single l 4) l) := by
  rw [XK, KM, KM]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  have e1 := U_eq x.S (single i 1 + single j (q + 1) + single l 2) l
  have e2 := U_eq x.S (single i 1 + single j (q + 1) + single l 3) l
  rw [add_assoc (single i 1 + single j (q + 1)), ← single_add] at e1 e2
  rw [show x.U (single i 1 + single j (q + 1) + single l 2) l = _ from e1, e2]
  norm_num; ring

theorem XK1 (A : ℝ) (q : ℕ) (hq : 1 ≤ q) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (XK x 1 (q + 1)) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A (1 + (q + 1) + 4)
  obtain ⟨c2, c20, h2⟩ := KM_le A q 1 (by omega)
  obtain ⟨c3, c30, h3⟩ := KM_le A q 2 (by omega)
  obtain ⟨c4, c40, h4⟩ := KQ_high A q 2 (by omega)
  have : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (KQ x q 1) ≤ E x 1 1 5 c := by
    rcases Nat.lt_or_ge 1 q with hh | hh
    · exact KQ_high A q 1 (by omega)
    · obtain rfl : q = 1 := by omega
      exact KQ11 A
  obtain ⟨c5, c50, h5⟩ := this
  refine ⟨(c2 + c5) + (c3 + c4) + 2 * |CC A| ^ 2 * c1, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1
  have p1 : x.s ^ (2 * ((1 + (q + 1) + 4 + 1) / 2)) ≤ x.s ^ 8 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  have k : x.N (∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * x.U (single i 1 + single j (q + 1) + single l 4) l)) ≤ E x 1 1 5 (2 * |CC A| ^ 2 * c1) := by
    refine (Ksum1 h (c1 * x.s ^ 6 * x.Y) _ fun i j l => ((h1 x h _ (dg3 _ _ _ _ _ _)).2 l).trans ?_).trans
      ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
    · calc _ ≤ c1 * x.s ^ 8 * x.Y := by gcongr
        _ = _ := by ring
    · rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring
  have a1 : x.N (KM x q 1) ≤ E x 1 1 5 c2 + E x 1 1 5 c5 := by
    have := N_add x (KM x q 1 - KQ x q 1) (KQ x q 1)
    rw [sub_add_cancel] at this; exact this.trans (add_le_add (h2 x h) (h5 x h))
  have a2 : x.N (KM x q 2) ≤ E x 1 1 5 c3 + E x 1 1 5 c4 := by
    have := N_add x (KM x q 2 - KQ x q 2) (KQ x q 2)
    rw [sub_add_cancel] at this; exact this.trans (add_le_add (h3 x h) (h4 x h))
  rw [XK1_eq h]
  simp only [← E_add]
  exact (N_add x _ _).trans (add_le_add ((N_sub x _ _).trans (add_le_add a1 a2)) k)

theorem XK22 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (XK x 2 2) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := U222 A
  obtain ⟨c2, c20, h2⟩ := RS A
  obtain ⟨c3, c30, h3⟩ := PPsum A
  refine ⟨2 * |CC A| ^ 2 * c1 + 32 * c3 * |A| * |CC A| ^ 2 + (4 * |CC A| ^ 2 * c2 + 8 * |CC A| ^ 3 * c2), by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1; have hA := h.A1
  have z1 : ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (x.c i * (x.c j * x.c l) * x.F)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have : ∀ j, ∑ l, x.B i j * (x.B i l * (x.c i * (x.c j * x.c l) * x.F)) = (x.B i j * x.c j) * ∑ l, x.B i l * (x.c i * x.c l * x.F) := fun j => by
      simp only [mul_sum]; exact sum_congr rfl fun l _ => by ring
    simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]
  have z2 : ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (2 * (x.c l * (x.B i j * x.B i j)) * x.F)) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    have : ∀ l, x.B i j * (x.B i l * (2 * (x.c l * (x.B i j * x.B i j)) * x.F)) = (x.B i l * x.c l) * (x.B i j * (2 * (x.B i j * x.B i j) * x.F)) := fun l => by ring
    simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]
  have z3 : ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (2 * (x.c j * (x.B i l * x.B i l)) * x.F)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun l _ => ?_
    have : ∀ j, x.B i j * (x.B i l * (2 * (x.c j * (x.B i l * x.B i l)) * x.F)) = (x.B i j * x.c j) * (x.B i l * (2 * (x.B i l * x.B i l) * x.F)) := fun l => by ring
    simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]
  have p : ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (x.c i * (2 * (x.B j l * x.B j l)) * x.F)) =
      mo 1 2 * ∑ j, ∑ l, PP x (ca x) (cb x) j l * (2 * (x.B j l * x.B j l) * x.F) := by
    simp only [PP, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    rw [c_ty h]
    simp only [smul_mul_assoc, mul_smul_comm]; congr 1; ring
  have e : XK x 2 2 = ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (x.U (single i 2 + single j 2 + single l 2) l - l6 x i j l * x.F)) +
      mo 1 2 * ∑ j, ∑ l, PP x (ca x) (cb x) j l * (2 * (x.B j l * x.B j l) * x.F) +
      ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (((8 : ℕ) : PowerSeries ℝ) * (x.B i j * x.B j l * x.B i l) * x.F)) := by
    rw [← p, ← add_zero (_ + ∑ i, ∑ j, ∑ l, _), ← z1, ← add_zero (_ + ∑ i, ∑ j, ∑ l, _), ← z2, ← add_zero (_ + ∑ i, ∑ j, ∑ l, _), ← z3, XK]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [l6]; push_cast; ring
  rw [e, ← E_add, ← E_add]
  refine (N_add x _ _).trans (add_le_add ((N_add x _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Ksum1 h (c1 * x.s ^ 6 * x.Y) _ fun i j l => (h1 x h i j l).trans (le_of_eq (by ring))).trans
      ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
    rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring
  · have := h3 x h (ca x) (cb x) (2 * (CC A ^ 2 * x.s ^ 3) * x.Y) (fun j l => 2 * (x.B j l * x.B j l) * x.F) fun j l => by
      have := N_mul_le x (natm x 2 (N_mul_le x (B_ent h j l) (B_ent h j l))) (le_refl x.Y)
      push_cast at this
      exact this.trans (le_of_eq (by ring))
    refine (N_mul_le x (N_mo x 1 2) this).trans ?_
    have cb := cab_le h
    rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A), abs_of_nonneg (by linarith : 0 ≤ A), abs_one]
    calc _ ≤ 1 * 4 ^ 2 * (c3 * (2 * A * x.s ^ 2) * (2 * (CC A ^ 2 * x.s ^ 3) * x.Y)) := by gcongr
      _ = 64 * c3 * A * CC A ^ 2 * x.s ^ 5 * x.Y := by ring
      _ = _ := by ring
  · set b : x.V → x.V → ℝ := fun i j => x.N (x.B i j) with hb
    set r : x.V → x.V → ℝ := fun i j => x.N (Rem x 1 i j) with hr
    have b0 : ∀ i j, 0 ≤ b i j := fun i j => N0 x _
    have r0 : ∀ i j, 0 ≤ r i j := fun i j => N0 x _
    have q1 : x.N (∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * (((8 : ℕ) : PowerSeries ℝ) * (x.B i j * x.B j l * x.B i l) * x.F))) ≤
        ∑ i, ∑ j, ∑ l, 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (b i j * b i l * (r i j + r j l + r i l)) := by
      refine (N_sum x _ _).trans (sum_le_sum fun i _ => (N_sum x _ _).trans (sum_le_sum fun j _ => (N_sum x _ _).trans (sum_le_sum fun l _ => ?_)))
      have t3 := (mul3 x (x.B i j) (x.B j l) (x.B i l)).trans (three h i j l)
      have t4 := N_mul_le x (natm x 8 t3) (le_refl x.Y)
      have t5 := N_mul_le x (le_refl (x.N (x.B i j))) (N_mul_le x (le_refl (x.N (x.B i l))) t4)
      refine t5.trans (le_of_eq ?_)
      simp only [hb, hr]; push_cast; ring
    refine q1.trans ?_
    simp only [← mul_sum]
    have row : ∀ i, ∑ t, b i t ≤ CC A := fun i => B_row h i
    have s2 : ∑ i, ∑ j, ∑ l, b i j * b i l * r i j ≤ CC A * (c2 * x.s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 x h).2 (by linarith))
      simp only [mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have : ∀ l, b i j * b i l * r i j = b i l * (b i j * r i j) := fun l => by ring
      simp only [this]; rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row i) (mul_nonneg (b0 i j) (r0 i j))
    have s3 : ∑ i, ∑ j, ∑ l, b i j * b i l * r i l ≤ CC A * (c2 * x.s) := by
      refine le_trans (le_of_eq ?_) s2
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    have s1 := (h2 x h).1
    simp only [mul_add, sum_add_distrib] at s1 s2 s3 ⊢
    rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]
    have w0 : 0 ≤ 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) := by positivity
    calc _ ≤ 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (CC A * (c2 * x.s)) + 8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (c2 * x.s) +
          8 * (CC A ^ 2 * x.s ^ 4 * x.Y) * (CC A * (c2 * x.s)) := by gcongr
      _ = _ := by ring

end DiagonalSecond
