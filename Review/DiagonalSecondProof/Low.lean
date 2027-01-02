module

public import Review.DiagonalSecondProof.Prods

@[expose] public section

/-! # M_a in degrees up to four, relative to F = M_0 -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

abbrev Ctx.F (x : Ctx) : PowerSeries ℝ := x.M 0

/-- The leading part of B_jj. -/
def Ctx.c (x : Ctx) (j : x.V) : PowerSeries ℝ := mo (-(x.S ^ 2) j j) 2

/-- The two values of c. -/
def ca (x : Ctx) : ℝ := -(x.α / x.n)
def cb (x : Ctx) : ℝ := -(x.α * x.m / x.n ^ 2)

theorem c_ty (h : Ok A x) (j : x.V) : x.c j = ty x (ca x) (cb x) j • mo 1 2 := by
  rw [Ctx.c, S2_diag h, mo_smul, mul_one]; congr 1
  have := ty_smul (x := x) (x.α / x.n) (x.α * x.m / x.n ^ 2) (-1) j
  rw [ca, cb]; rw [neg_one_mul, neg_one_mul, neg_one_mul] at this; exact this

theorem cab_le (h : Ok A x) : |ca x| + |cb x| ≤ 2 * A * x.s ^ 2 := by
  have hn := h.n0; have h0 := h.α0; have h1 := h.αA; have hs := h.s0
  have hm : (x.m : ℝ) ≤ x.n := by exact_mod_cast h.good.mn
  have e1 : x.α / x.n = x.α * x.s ^ 2 := by rw [div_eq_mul_one_div, h.inv]
  have e2 : x.α * x.m / x.n ^ 2 ≤ x.α / x.n := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hm), mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hm)) hn.le]
  rw [ca, cb, abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have : x.α * x.s ^ 2 ≤ A * x.s ^ 2 := by gcongr
  linarith

theorem c_le (h : Ok A x) (j : x.V) : x.N (x.c j) ≤ 32 * A * x.s ^ 2 := by
  rw [c_ty h, N_smul]
  have h1 := (ty_le (x := x) (ca x) (cb x) j).trans (cab_le h)
  have h2 := N_mo x 1 2
  have hs := h.s0; have hA := h.A1
  calc _ ≤ (2 * A * x.s ^ 2) * (|1| * 4 ^ 2) := mul_le_mul h1 h2 (N0 x _) (by positivity)
    _ = _ := by norm_num; ring

theorem c_ker (h : Ok A x) (a b : ℝ) (i : x.V) : ∑ j, ty x a b j • (x.B i j * x.c j) = 0 := by
  have : ∀ j, ty x a b j • (x.B i j * x.c j) = (ty x (a * ca x) (b * cb x) j • x.B i j) * mo 1 2 := fun j => by
    rw [c_ty h, ← ty_mul, mul_smul_comm, smul_smul, smul_mul_assoc]
  simp only [this]; rw [← sum_mul, B_ker h, zero_mul]

theorem c_ker' (h : Ok A x) (i : x.V) : ∑ j, x.B i j * x.c j = 0 := by
  have : ∀ j, x.B i j * x.c j = (ty x (ca x) (cb x) j • x.B i j) * mo 1 2 := fun j => by
    rw [c_ty h, mul_smul_comm, smul_mul_assoc]
  simp only [this]; rw [← sum_mul, B_ker h, zero_mul]

theorem B_diag (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ j : x.V, x.N (x.B j j - x.c j) ≤ c * x.s ^ 4 := by
  obtain ⟨c, c0, hc⟩ := Rem_ent A 3
  refine ⟨c, c0, fun x h j => ?_⟩
  have : x.B j j - x.c j = Rem x 3 j j := by
    rw [B_same (same_self j), Rem1_split, Ctx.c, add_sub_cancel_left]; exact Rem_same (same_self j) 1
  rw [this]; exact hc x h j j

/-- One step of the hierarchy, as a bound. -/
theorem step_le (h : Ok A x) (i : x.V) (u : x.V → PowerSeries ℝ) {e : ℝ} (hu : ∀ j, x.N (u j) ≤ e) :
    x.N (∑ j, x.B i j * u j) ≤ CC A * e := by
  have e0 : 0 ≤ e := (N0 x _).trans (hu i)
  exact (N_sum_mul x _ _ hu).trans (mul_le_mul_of_nonneg_right (B_row h i) e0)

theorem dg1 {V : Type*} (i : V) (k : ℕ) : (single i k : V →₀ ℕ).degree = k := by simp
theorem dg2 {V : Type*} (i j : V) (k l : ℕ) : (single i k + single j l : V →₀ ℕ).degree = k + l := by rw [map_add]; simp
theorem dg3 {V : Type*} (i j t : V) (k l m : ℕ) : (single i k + single j l + single t m : V →₀ ℕ).degree = k + l + m := by
  rw [map_add, map_add]; simp

theorem M2c (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ j : x.V, x.N (x.M (single j 2) - x.c j * x.F) ≤ c * x.s ^ 4 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A 3
  obtain ⟨c2, c20, h2⟩ := B_diag A
  refine ⟨|CC A| * c1 + c2, by positivity, fun x h j => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x
  have e := rec1 x.S h.sm.sym h.sm.row j j 1
  rw [← single_add] at e
  have e' : x.M (single j 2) - x.c j * x.F = ∑ t, x.B j t * x.U (single j 1 + single t 2) t + (x.B j j - x.c j) * x.F := by
    rw [show x.M (single j 2) = DiagonalExpansion.M x.S (single j (1 + 1)) from rfl, e]; simp; ring
  rw [e']
  refine (N_add x _ _).trans ?_
  have t1 := step_le h j (fun t => x.U (single j 1 + single t 2) t) (fun t => (h1 x h _ (dg2 _ _ _ _)).2 t)
  have t2 := N_mul_le x (h2 x h j) (le_refl x.Y)
  rw [abs_of_nonneg (by linarith : 0 ≤ CC A)]
  refine (add_le_add t1 t2).trans (le_of_eq (by norm_num; ring))

theorem M1s (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ j : x.V, x.N (x.M (single j 1)) ≤ c * x.s ^ 4 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A 3
  obtain ⟨c2, c20, h2⟩ := M2c A
  refine ⟨|CC A| * (c2 + c1), by positivity, fun x h j => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x
  have e := rec_M x.S h.sm.sym h.sm.row 0 j
  have e' : x.M (single j 1) = ∑ k, x.B j k * ((x.M (single k 2) - x.c k * x.F) - x.U (single k 3) k) := by
    have z : ∑ k, x.B j k * (x.c k * x.F) = 0 := by simp only [← mul_assoc]; rw [← sum_mul, c_ker' h, zero_mul]
    rw [zero_add] at e
    rw [show x.M (single j 1) = DiagonalExpansion.M x.S (single j 1) from rfl, e, ← sub_zero (∑ k, _), ← z, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := U_eq x.S (single k 2) k
    rw [← single_add] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, zero_smul, zero_add]
    rw [this]; ring
  rw [e']
  have t1 := step_le h j (fun k => (x.M (single k 2) - x.c k * x.F) - x.U (single k 3) k) (e := (c2 + c1) * x.s ^ 4 * x.Y) (fun k => by
    refine (N_sub x _ _).trans ((add_le_add (h2 x h k) ((h1 x h _ (dg1 _ _)).2 k)).trans (le_of_eq (by norm_num; ring))))
  rw [abs_of_nonneg (by linarith : 0 ≤ CC A)]
  exact t1.trans (le_of_eq (by ring))

theorem M11 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ j k : x.V, x.N (x.M (single k 1 + single j 1) - x.B j k * x.F) ≤ c * x.s ^ 4 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A 3
  refine ⟨|CC A| * c1, by positivity, fun x h j k => ?_⟩
  have hC := h.C1
  have e := rec1 x.S h.sm.sym h.sm.row j k 1
  have e' : x.M (single k 1 + single j 1) - x.B j k * x.F = ∑ t, x.B j t * x.U (single k 1 + single t 2) t := by
    rw [show x.M (single k 1 + single j 1) = DiagonalExpansion.M x.S (single k 1 + single j 1) from rfl, e]; simp
  rw [e', abs_of_nonneg (by linarith : 0 ≤ CC A)]
  exact (step_le h j _ (fun t => (h1 x h _ (dg2 _ _ _ _)).2 t)).trans (le_of_eq (by norm_num; ring))

/-- Degree 2 + 2. -/
theorem M22 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ j k : x.V,
    x.N (x.M (single j 2 + single k 2) - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F) ≤ c * x.s ^ 6 * x.Y ∧
    x.N (x.U (single j 2 + single k 2) k - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F) ≤ c * x.s ^ 6 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A 5
  obtain ⟨c2, c20, h2⟩ := M2c A
  obtain ⟨c3, c30, h3⟩ := M11 A
  obtain ⟨c4, c40, h4⟩ := B_diag A
  obtain ⟨c5, c50, h5⟩ := size A 2
  refine ⟨c4 * c5 + 32 * |A| * c2 + 2 * |CC A| * c3 + |CC A| * c1 + c1, by positivity, fun x h j k => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x; have hA := h.A1
  have e := rec2 x.S h.sm.sym h.sm.row j j k
  have hs' : (single j 1 + single k 2 + single j 1 : x.V →₀ ℕ) = single j 2 + single k 2 := by
    rw [show 2 = 1 + 1 from rfl, single_add j]; abel
  rw [hs'] at e
  have e' : x.M (single j 2 + single k 2) - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F =
      (x.B j j - x.c j) * x.M (single k 2) + x.c j * (x.M (single k 2) - x.c k * x.F) +
      ((2 : ℕ) : PowerSeries ℝ) * (x.B j k * (x.M (single j 1 + single k 1) - x.B k j * x.F)) +
      ∑ t, x.B j t * x.U (single j 1 + single k 2 + single t 2) t := by
    rw [show x.M (single j 2 + single k 2) = DiagonalExpansion.M x.S (single j 2 + single k 2) from rfl, e, B_sym h k j]; push_cast; ring
  have t1 := N_mul_le x (h4 x h j) ((h5 x h _ (dg1 k 2)).1)
  have t2 := N_mul_le x (c_le h j) (h2 x h k)
  have t3 := N_mul_le x (B_ent h j k) (h3 x h k j)
  have t4 := step_le h j _ (fun t => (h1 x h (single j 1 + single k 2 + single t 2) (dg3 _ _ _ _ _ _)).2 t)
  have m : x.N (x.M (single j 2 + single k 2) - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F) ≤
      (c4 * c5 + 32 * A * c2 + 2 * CC A * c3 + CC A * c1) * x.s ^ 6 * x.Y := by
    rw [e']
    have t3' : x.N (((2 : ℕ) : PowerSeries ℝ) * (x.B j k * (x.M (single j 1 + single k 1) - x.B k j * x.F))) ≤
        2 * (CC A * x.s ^ 2 * (c3 * x.s ^ 4 * x.Y)) := by rw [N_nat]; push_cast; linarith
    refine (N_add x _ _).trans ((add_le_add ((N_add x _ _).trans (add_le_add ((N_add x _ _).trans (add_le_add t1 t2)) t3')) t4).trans ?_)
    exact le_of_eq (by norm_num; ring)
  rw [abs_of_nonneg (by linarith : 0 ≤ CC A), abs_of_nonneg (by linarith : 0 ≤ A)]
  have t0 : 0 ≤ c1 * x.s ^ 6 * x.Y := by positivity
  have t5 := (h1 x h (single j 2 + single k 2 + single k 1) (dg3 _ _ _ _ _ _)).2 k
  norm_num at t5
  rw [add_mul _ c1, add_mul _ (c1 * x.s ^ 6)]
  refine ⟨by linarith, ?_⟩
  rw [show x.U (single j 2 + single k 2) k = x.M (single j 2 + single k 2) - x.U (single j 2 + single k 2 + single k 1) k from U_eq _ _ _,
    sub_right_comm]
  exact (N_sub x _ _).trans (add_le_add m t5)

end DiagonalSecond
