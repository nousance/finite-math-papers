module

public import Review.DiagonalSecondProof.Sums

@[expose] public section

/-! # Degrees five and six: sums with three and four entries -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

theorem pick (a : x.V →₀ ℕ) (t i : x.V) (p : ℕ) :
    ∑ l, x.B t l * (((single i p : x.V →₀ ℕ) l : ℝ) • x.M (a - single l 1)) = (p : PowerSeries ℝ) * (x.B t i * x.M (a - single i 1)) := by
  rw [sum_eq_single i (by intro j _ hj; simp [Finsupp.single_apply, hj.symm]) (by simp), Finsupp.single_eq_same,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; ring

theorem sub_one (i : x.V) (p : ℕ) (b : x.V →₀ ℕ) : single i (p + 1) + b - single i 1 = single i p + b := by
  ext t; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega

theorem rec2g (h : Ok A x) (i j t : x.V) (p q : ℕ) : x.M (single i (p + 1) + single j (q + 1) + single t 1) =
    ((p + 1 : ℕ) : PowerSeries ℝ) * (x.B t i * x.M (single i p + single j (q + 1))) +
    ((q + 1 : ℕ) : PowerSeries ℝ) * (x.B t j * x.M (single i (p + 1) + single j q)) +
    ∑ l, x.B t l * x.U (single i (p + 1) + single j (q + 1) + single l 2) l := by
  have e := rec_M x.S h.sm.sym h.sm.row (single i (p + 1) + single j (q + 1)) t
  have p1 := pick (single i (p + 1) + single j (q + 1)) t i (p + 1)
  have p2 := pick (single i (p + 1) + single j (q + 1)) t j (q + 1)
  rw [sub_one] at p1
  rw [add_comm (single i (p + 1)) (single j (q + 1)), sub_one, add_comm (single j q)] at p2
  rw [show x.M _ = DiagonalExpansion.M x.S _ from rfl, e, ← p1, ← p2, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [Finsupp.add_apply, add_comm (single j (q + 1)) (single i (p + 1))]
  push_cast
  rw [mul_add, add_smul, mul_add]

theorem rec3g (h : Ok A x) (i j k t : x.V) : x.M (single i 1 + single j 2 + single k 2 + single t 1) =
    x.B t i * x.M (single j 2 + single k 2) + 2 * (x.B t j * x.M (single i 1 + single j 1 + single k 2)) +
    2 * (x.B t k * x.M (single i 1 + single j 2 + single k 1)) + ∑ l, x.B t l * x.U (single i 1 + single j 2 + single k 2 + single l 2) l := by
  have e := rec_M x.S h.sm.sym h.sm.row (single i 1 + single j 2 + single k 2) t
  have p1 := pick (single i 1 + single j 2 + single k 2) t i 1
  have p2 := pick (single i 1 + single j 2 + single k 2) t j 2
  have p3 := pick (single i 1 + single j 2 + single k 2) t k 2
  have s1 : single i 1 + single j 2 + single k 2 - single i 1 = (single j 2 + single k 2 : x.V →₀ ℕ) := by
    rw [add_assoc]; have := sub_one i 0 (single j 2 + single k 2); simpa using this
  have s2 : single i 1 + single j 2 + single k 2 - single j 1 = (single i 1 + single j 1 + single k 2 : x.V →₀ ℕ) := by
    have := sub_one j 1 (single i 1 + single k 2)
    rw [show single i 1 + single j 2 + single k 2 = (single j (1 + 1) + (single i 1 + single k 2) : x.V →₀ ℕ) by norm_num; abel, this]; abel
  have s3 : single i 1 + single j 2 + single k 2 - single k 1 = (single i 1 + single j 2 + single k 1 : x.V →₀ ℕ) := by
    have := sub_one k 1 (single i 1 + single j 2)
    rw [show single i 1 + single j 2 + single k 2 = (single k (1 + 1) + (single i 1 + single j 2) : x.V →₀ ℕ) by norm_num; abel, this]; abel
  rw [s1, Nat.cast_one, one_mul] at p1
  rw [s2] at p2; rw [s3] at p3
  push_cast at p2 p3
  rw [show x.M _ = DiagonalExpansion.M x.S _ from rfl, e, ← p1, ← p2, ← p3, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [Finsupp.add_apply, Finsupp.add_apply]
  push_cast
  rw [mul_add, add_smul, add_smul, mul_add, mul_add]

/-- The leading part in degree 1 + 1 + 2. -/
theorem M112 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i j k : x.V,
    x.N (x.M (single i 1 + single j 1 + single k 2) - (x.B i j * x.c k + 2 * (x.B i k * x.B j k)) * x.F) ≤ c * x.s ^ 6 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A 5
  obtain ⟨c2, c20, h2⟩ := M2c A
  obtain ⟨c3, c30, h3⟩ := M11 A
  refine ⟨|CC A| * c2 + 2 * |CC A| * c3 + |CC A| * c1, by positivity, fun x h i j k => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x
  have e := rec2g h j k i 0 1
  have t2 := N_mul_le x (B_ent h i j) (h2 x h k)
  have t3 := natm x 2 (N_mul_le x (B_ent h i k) (h3 x h k j))
  have t4 := step_le h i _ (fun t => (h1 x h (single j 1 + single k 2 + single t 2) (dg3 _ _ _ _ _ _)).2 t)
  have e' : x.M (single i 1 + single j 1 + single k 2) - (x.B i j * x.c k + 2 * (x.B i k * x.B j k)) * x.F =
      x.B i j * (x.M (single k 2) - x.c k * x.F) + ((2 : ℕ) : PowerSeries ℝ) * (x.B i k * (x.M (single j 1 + single k 1) - x.B k j * x.F)) +
      ∑ t, x.B i t * x.U (single j 1 + single k 2 + single t 2) t := by
    rw [show (single i 1 + single j 1 + single k 2 : x.V →₀ ℕ) = single j (0 + 1) + single k (1 + 1) + single i 1 by norm_num; abel, e, B_sym h k j]
    simp only [Finsupp.single_zero, zero_add, Nat.cast_one]; norm_num; ring
  rw [e', abs_of_nonneg (by linarith : 0 ≤ CC A)]
  exact (N_add x _ _).trans ((add_le_add ((N_add x _ _).trans (add_le_add t2 t3)) t4).trans (le_of_eq (by norm_num; ring)))

/-- The leading part in degree 2 + 2 + 2. -/
def l6 (x : Ctx) (i j k : x.V) : PowerSeries ℝ := x.c i * (x.c j * x.c k + 2 * (x.B j k * x.B j k)) + 2 * (x.c k * (x.B i j * x.B i j)) +
  2 * (x.c j * (x.B i k * x.B i k)) + 8 * (x.B i j * x.B j k * x.B i k)

theorem U222 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i j k : x.V,
    x.N (x.U (single i 2 + single j 2 + single k 2) k - l6 x i j k * x.F) ≤ c * x.s ^ 8 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A 7
  obtain ⟨c2, c20, h2⟩ := M22 A
  obtain ⟨c3, c30, h3⟩ := M112 A
  obtain ⟨c4, c40, h4⟩ := B_diag A
  obtain ⟨c5, c50, h5⟩ := size A 4
  refine ⟨c4 * c5 + 32 * |A| * c2 + 2 * |CC A| * c3 + 2 * |CC A| * c3 + |CC A| * c1 + c1, by positivity, fun x h i j k => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x; have hA := h.A1
  have e := rec3g h i j k i
  rw [show (single i 1 + single j 2 + single k 2 + single i 1 : x.V →₀ ℕ) = single i 2 + single j 2 + single k 2 by
    rw [show 2 = 1 + 1 from rfl, single_add i]; abel] at e
  have t1 := N_mul_le x (h4 x h i) ((h5 x h _ (dg2 j k 2 2)).1)
  have t2 := N_mul_le x (c_le h i) (h2 x h j k).1
  have t3 := natm x 2 (N_mul_le x (B_ent h i j) (h3 x h i j k))
  have t3' := natm x 2 (N_mul_le x (B_ent h i k) (h3 x h i k j))
  have t4 := step_le h i _ (fun t => (h1 x h (single i 1 + single j 2 + single k 2 + single t 2) (by rw [map_add, dg3]; simp)).2 t)
  have t5 := (h1 x h (single i 2 + single j 2 + single k 2 + single k 1) (by rw [map_add, dg3]; simp)).2 k
  have e' : x.U (single i 2 + single j 2 + single k 2) k - l6 x i j k * x.F =
      (x.B i i - x.c i) * x.M (single j 2 + single k 2) + x.c i * (x.M (single j 2 + single k 2) - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F) +
      ((2 : ℕ) : PowerSeries ℝ) * (x.B i j * (x.M (single i 1 + single j 1 + single k 2) - (x.B i j * x.c k + 2 * (x.B i k * x.B j k)) * x.F)) +
      ((2 : ℕ) : PowerSeries ℝ) * (x.B i k * (x.M (single i 1 + single k 1 + single j 2) - (x.B i k * x.c j + 2 * (x.B i j * x.B k j)) * x.F)) +
      ∑ t, x.B i t * x.U (single i 1 + single j 2 + single k 2 + single t 2) t - x.U (single i 2 + single j 2 + single k 2 + single k 1) k := by
    rw [show x.U (single i 2 + single j 2 + single k 2) k = x.M (single i 2 + single j 2 + single k 2) - x.U (single i 2 + single j 2 + single k 2 + single k 1) k
      from U_eq _ _ _, e, l6, show (single i 1 + single k 1 + single j 2 : x.V →₀ ℕ) = single i 1 + single j 2 + single k 1 by abel, B_sym h k j]
    push_cast; ring
  rw [e', abs_of_nonneg (by linarith : 0 ≤ CC A), abs_of_nonneg (by linarith : 0 ≤ A)]
  refine (N_sub x _ _).trans ((add_le_add ((N_add x _ _).trans (add_le_add ((N_add x _ _).trans (add_le_add ((N_add x _ _).trans (add_le_add
    ((N_add x _ _).trans (add_le_add t1 t2)) t3)) t3')) t4)) t5).trans (le_of_eq (by norm_num; ring)))

/-! ## Sums -/

theorem Ksum (h : Ok A x) (a b e : ℝ) (v : x.V → x.V → x.V → PowerSeries ℝ) (hv : ∀ i j l, x.N (v i j l) ≤ e * x.s ^ 2) :
    x.N (∑ i, ∑ j, ∑ l, ty x a b i • (x.B i j * (x.B i l * v i j l))) ≤ 2 * CC A ^ 2 * (|a| + |b|) * e := by
  simp only [← smul_sum, ← mul_sum]
  refine (totw h a b (fun i => ∑ j, x.B i j * ∑ l, x.B i l * v i j l) (e := CC A ^ 2 * e) fun i => ?_).trans (le_of_eq (by ring))
  exact (step_le h i _ fun j => step_le h i _ (hv i j)).trans (le_of_eq (by ring))

theorem Qsum (h : Ok A x) (a b e : ℝ) (v : x.V → x.V → x.V → x.V → PowerSeries ℝ) (hv : ∀ i j l t, x.N (v i j l t) ≤ e * x.s ^ 2) :
    x.N (∑ i, ∑ j, ∑ l, ∑ t, ty x a b i • (x.B i j * (x.B i l * (x.B i t * v i j l t)))) ≤ 2 * CC A ^ 3 * (|a| + |b|) * e := by
  simp only [← smul_sum, ← mul_sum]
  refine (totw h a b (fun i => ∑ j, x.B i j * ∑ l, x.B i l * ∑ t, x.B i t * v i j l t) (e := CC A ^ 3 * e) fun i => ?_).trans (le_of_eq (by ring))
  exact (step_le h i _ fun j => step_le h i _ fun l => step_le h i _ (hv i j l)).trans (le_of_eq (by ring))

/-- Two of three indices are on the same side. -/
theorem three (h : Ok A x) (i j k : x.V) : x.N (x.B i j) * x.N (x.B j k) * x.N (x.B i k) ≤
    CC A ^ 2 * x.s ^ 4 * (x.N (Rem x 1 i j) + x.N (Rem x 1 j k) + x.N (Rem x 1 i k)) := by
  have b1 := B_ent h i j; have b2 := B_ent h j k; have b3 := B_ent h i k
  have r1 := N0 x (Rem x 1 i j); have r2 := N0 x (Rem x 1 j k); have r3 := N0 x (Rem x 1 i k)
  have n1 := N0 x (x.B i j); have n2 := N0 x (x.B j k); have n3 := N0 x (x.B i k)
  have hC := h.C1; have hs := h.s0
  set u := CC A * x.s ^ 2 with hu
  have u0 : 0 ≤ u := by positivity
  rw [show CC A ^ 2 * x.s ^ 4 = u * u by rw [hu]; ring]
  have : same i j ∨ same j k ∨ same i k := by
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;> simp [same]
  rcases this with hh | hh | hh
  · rw [← B_same hh]
    calc _ = x.N (x.B i j) * (x.N (x.B j k) * x.N (x.B i k)) := by ring
      _ ≤ x.N (x.B i j) * (u * u) := by gcongr
      _ ≤ (x.N (x.B i j) + x.N (Rem x 1 j k) + x.N (Rem x 1 i k)) * (u * u) := by gcongr; linarith
      _ = _ := by ring
  · rw [← B_same hh]
    calc _ = x.N (x.B j k) * (x.N (x.B i j) * x.N (x.B i k)) := by ring
      _ ≤ x.N (x.B j k) * (u * u) := by gcongr
      _ ≤ (x.N (Rem x 1 i j) + x.N (x.B j k) + x.N (Rem x 1 i k)) * (u * u) := by gcongr; linarith
      _ = _ := by ring
  · rw [← B_same hh]
    calc _ = x.N (x.B i k) * (x.N (x.B i j) * x.N (x.B j k)) := by ring
      _ ≤ x.N (x.B i k) * (u * u) := by gcongr
      _ ≤ (x.N (Rem x 1 i j) + x.N (Rem x 1 j k) + x.N (x.B i k)) * (u * u) := by gcongr; linarith
      _ = _ := by ring

theorem RS (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x →
    ∑ i, ∑ j, ∑ l, x.N (x.B i j) * x.N (x.B i l) * x.N (Rem x 1 j l) ≤ c * x.s ∧
    ∑ i, ∑ j, x.N (x.B i j) * x.N (Rem x 1 i j) ≤ c * x.s := by
  obtain ⟨c1, c10, h1⟩ := Rem_l1 A 1
  refine ⟨2 * |CC A| ^ 2 * c1 + 2 * |CC A| * c1, by positivity, fun x h => ?_⟩
  have hC := h.C1; have hs := h.s0; have hn := h.ns
  rw [abs_of_nonneg (by linarith : 0 ≤ CC A)]
  have r : ∀ j, ∑ l, x.N (Rem x 1 j l) ≤ c1 * x.s := fun j => by simpa using h1 x h j
  constructor
  · have e1 : ∑ i, ∑ j, ∑ l, x.N (x.B i j) * x.N (x.B i l) * x.N (Rem x 1 j l) ≤ ∑ i : x.V, CC A * (CC A * x.s ^ 2 * (c1 * x.s)) := by
      refine sum_le_sum fun i _ => ?_
      calc _ ≤ ∑ j, x.N (x.B i j) * (CC A * x.s ^ 2 * (c1 * x.s)) := sum_le_sum fun j _ => by
            simp only [mul_assoc, ← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (N0 x _)
            calc _ ≤ ∑ l, CC A * x.s ^ 2 * x.N (Rem x 1 j l) := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (B_ent h i l) (N0 x _)
              _ ≤ _ := by rw [← mul_sum, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (r j) (by positivity)
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (B_row h i) (by positivity)
    rw [card_V h] at e1
    have e2 : 2 * (x.n : ℝ) * (CC A * (CC A * x.s ^ 2 * (c1 * x.s))) = 2 * CC A ^ 2 * c1 * x.s := by linear_combination 2 * CC A ^ 2 * c1 * x.s * hn
    have : 0 ≤ 2 * CC A * c1 * x.s := by positivity
    linarith
  · have e1 : ∑ i, ∑ j, x.N (x.B i j) * x.N (Rem x 1 i j) ≤ ∑ i : x.V, CC A * x.s ^ 2 * (c1 * x.s) := by
      refine sum_le_sum fun i _ => ?_
      calc _ ≤ ∑ l, CC A * x.s ^ 2 * x.N (Rem x 1 i l) := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (B_ent h i l) (N0 x _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (r i) (by positivity)
    rw [card_V h] at e1
    have e2 : 2 * (x.n : ℝ) * (CC A * x.s ^ 2 * (c1 * x.s)) = 2 * CC A * c1 * x.s := by linear_combination 2 * CC A * c1 * x.s * hn
    have : 0 ≤ 2 * CC A ^ 2 * c1 * x.s := by positivity
    linarith

end DiagonalSecond
