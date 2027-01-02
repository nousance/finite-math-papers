module

public import Review.DiagonalSecondProof.Poly

@[expose] public section

/-! # The part of the polynomial that depends on the table

Pol = Cst + t_4 z^4 + t_6 z^6 - 4 K_3 z^6 + 10 p t_4 z^5 + 18 w_4 z^6 with Cst depending on n, m, α only,
t_k = tr S^k = 2 tr (T T^t)^(k/2) and w_4 = Σ_j w_j (S^4)_jj for the weights w = (ca, cb) of size s^2. -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- c as a function of n, m, α. -/
def cc (x : Ctx) (j : x.V) : PowerSeries ℝ := ty x (ca x) (cb x) j • mo 1 2

def w4 (x : Ctx) : ℝ := ∑ j, ty x (ca x) (cb x) j * (x.S ^ 4) j j

/-- Constants. -/
def r2 (x : Ctx) : ℝ := ∑ j, ty x (x.α / x.n) (x.α * x.m / x.n ^ 2) j
def r5 (x : Ctx) : PowerSeries ℝ := ∑ j, (ty x (pa x (cb x)) (pb x (ca x)) j • mo 1 2) * cc x j
def r6 (x : Ctx) : PowerSeries ℝ := ∑ j, ty x (ca x) (cb x) j • cc x j
def r7 (x : Ctx) : ℝ := x.p * ∑ j, ty x (cb x * (x.α / x.n)) (ca x * (x.α * x.m / x.n ^ 2)) j
def r9 (x : Ctx) : ℝ := ∑ j, ty x (cb x * (x.α / x.n)) (ca x * (x.α * x.m / x.n ^ 2)) j * ty x (ca x) (cb x) j
def r4 (x : Ctx) : ℝ := x.p ^ 2 * r2 x + x.q ^ 2 * ∑ i, ∑ j, χ x j i ^ 2
def q4 (x : Ctx) : PowerSeries ℝ := ∑ i, ty x (ca x) (cb x) i • (((3 : ℕ) : PowerSeries ℝ) * (cc x i * cc x i))
def q2 (x : Ctx) : PowerSeries ℝ := ∑ i, -cc x i * cc x i

theorem tS2 (h : Ok A x) : tS x 2 = r2 x := sum_congr rfl fun j _ => S2_diag h j

theorem k5_eq (h : Ok A x) : k5 x = r5 x := sum_congr rfl fun j _ => by rw [c_ty h, cc]

theorem k6_eq (h : Ok A x) : k6 x = r6 x + mo (-w4 x) 4 := by
  rw [k6, r6, w4, ← sum_neg_distrib, ← mo_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_add, mo_smul, c_ty h, cc]; congr 2; ring

theorem k8_eq (h : Ok A x) : k8 x = mo (-w4 x) 6 := by
  rw [k8, w4, ← sum_neg_distrib, ← mo_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [c_ty h, mul_smul_comm, mo_mul, mo_smul]; congr 1; ring

theorem wS3 (h : Ok A x) (a b : ℝ) : ∑ i, ∑ j, ty x a b i * x.S i j ^ 3 = x.p * ∑ i, ∑ j, ty x a b i * x.S i j ^ 2 := by
  have z : ∑ i, ∑ j, x.q * (ty x a b i * χ x j i * x.S i j) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_sum]
    have := ty_ker h (a * Sum.elim (fun _ => 0) (fun _ => 1) j) (b * Sum.elim (fun i => act x.m i) (fun _ => 0) j) j
    rw [show ∑ i, ty x a b i * χ x j i * x.S i j = 0 by
      rw [← this]; exact sum_congr rfl fun i _ => by rw [χ_ty, S_sym i j, mul_comm], mul_zero]
  rw [mul_sum, ← sub_zero (∑ i, ∑ j, _), ← z]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have := sqS h i j
  linear_combination ty x a b i * x.S i j * this

theorem wS2 (h : Ok A x) (a b : ℝ) : ∑ i, ∑ j, ty x a b i * x.S i j ^ 2 = ∑ j, ty x (b * (x.α / x.n)) (a * (x.α * x.m / x.n ^ 2)) j := by
  rw [sum_comm]; exact sum_congr rfl fun j _ => S_wsq h a b j

theorem k7_eq (h : Ok A x) : k7 x = mo (2 * r7 x) 3 := by
  rw [r7, ← wS2 h, ← wS3 h, k7, mul_sum, ← mo_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← mo_sum]
  exact sum_congr rfl fun j _ => by rw [mo_smul]; congr 1; ring

theorem S4sum (h : Ok A x) : ∑ i, ∑ j, x.S i j ^ 4 = r4 x := by
  have z : ∑ i, ∑ j, 2 * x.p * x.q * (χ x j i * x.S i j) = 0 := by
    rw [sum_comm]; exact sum_eq_zero fun j _ => by rw [← mul_sum, χS h, mul_zero]
  have e : tS x 2 = ∑ i, ∑ j, x.S i j ^ 2 := by
    rw [tS]; refine sum_congr rfl fun i _ => ?_
    rw [sq, Matrix.mul_apply]; exact sum_congr rfl fun j _ => by rw [S_sym j i, sq]
  rw [r4, ← tS2 h, e, ← sub_zero (∑ i, ∑ j, _), ← z]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have := sqS h i j
  linear_combination (x.S i j ^ 2 + x.p * x.S i j + x.q * χ x j i) * this

theorem k9_eq (h : Ok A x) : k9 x = mo (r9 x) 6 + ((2 : ℕ) : PowerSeries ℝ) * mo (r4 x) 4 := by
  rw [k9, ← S4sum h]
  simp only [sum_add_distrib, ← mul_sum, ← mo_sum]
  congr 1
  rw [sum_comm, r9, ← mo_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← S_wsq h, sum_mul, ← mo_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [c_ty h, c_ty h, smul_mul_smul_comm, mo_mul, mo_smul, mo_mul]; congr 1; ring

/-- The part that depends on n, m, α only. -/
def Cst (x : Ctx) : PowerSeries ℝ :=
  -(mo (-r2 x) 2 + ((3 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (r6 x - ((3 : ℕ) : PowerSeries ℝ) * r5 x)) -
      ((4 : ℕ) : PowerSeries ℝ) * (mo 1 2 * mo (2 * r7 x) 3) + ((5 : ℕ) : PowerSeries ℝ) * (mo 1 2 * q4 x)) +
    (((2 : ℕ) : PowerSeries ℝ) * mo (x.p * r2 x) 3 + ((4 : ℕ) : PowerSeries ℝ) * (x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * q2 x)))) -
    (((3 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (r6 x - ((3 : ℕ) : PowerSeries ℝ) * r5 x)) -
      (((2 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (((3 : ℕ) : PowerSeries ℝ) * r5 x)) +
        ((3 : ℕ) : PowerSeries ℝ) * (mo (r9 x) 6 + ((2 : ℕ) : PowerSeries ℝ) * mo (r4 x) 4))) +
    (((4 : ℕ) : PowerSeries ℝ) * (mo 1 2 * mo (2 * r7 x) 3) + ((4 : ℕ) : PowerSeries ℝ) * (x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * q2 x)))) -
    ((5 : ℕ) : PowerSeries ℝ) * (mo 1 2 * q4 x)

theorem Pol_eq (h : Ok A x) : Pol x = Cst x + (mo (tS x 4) 4 + mo (tS x 6) 6 - ((4 : ℕ) : PowerSeries ℝ) * mo (K3 x) 6) +
    (((10 : ℕ) : PowerSeries ℝ) * mo (x.p * tS x 4) 5 + ((18 : ℕ) : PowerSeries ℝ) * mo (w4 x) 6) := by
  have e4 : t4 x (ca x) (cb x) = q4 x := sum_congr rfl fun j _ => by rw [c_ty h, cc]
  have e2 : ∑ j, -x.c j * x.c j = q2 x := sum_congr rfl fun j _ => by rw [c_ty h, cc]
  have m1 : mo (-(2 * (x.p * tS x 4))) 5 = -(((2 : ℕ) : PowerSeries ℝ) * mo (x.p * tS x 4) 5) := by rw [mo_nat, mo_neg]; push_cast; rfl
  have m2 : mo 1 2 * mo (-w4 x) 4 = -mo (w4 x) 6 := by rw [mo_mul, mo_neg]; congr 1; ring
  rw [Pol, Cst, e4, e2, k5_eq h, k6_eq h, k7_eq h, k8_eq h, k9_eq h, tS2 h, m1, ← mo_neg (w4 x), ← mo_neg (w4 x), ← mo_neg (tS x 4), ← mo_neg (tS x 6),
    mo_neg (w4 x) 4]
  rw [mul_sub (mo 1 2), mul_add (mo 1 2) (r6 x), m2]
  push_cast; ring

/-- Cst does not see the table. -/
theorem Cst_same (n m K : ℕ) (T T' : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Cst ⟨n, m, K, T, α⟩ = Cst ⟨n, m, K, T', α⟩ := rfl

/-- 2 z F' = (Cst + ...) F + O(s^5 F). -/
theorem logder_pol (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (D x.F - ((1 / 2 : ℝ) • Pol x) * x.F) ≤ c * x.s ^ 5 * x.Y := by
  obtain ⟨c, c0, h1⟩ := logder A
  obtain ⟨d, d0, h2⟩ := Θs A
  refine ⟨c + d, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x
  have e : D x.F - ((1 / 2 : ℝ) • Pol x) * x.F = (D x.F - ((1 / 2 : ℝ) • Θ x) * x.F) + ((1 / 2 : ℝ) • (Θ x - Pol x)) * x.F := by
    rw [smul_sub]; ring
  rw [e]
  have t : x.N ((1 / 2 : ℝ) • (Θ x - Pol x)) ≤ d * x.s ^ 5 := by
    rw [N_smul, abs_of_pos (by norm_num)]
    have := h2 x h; have : 0 ≤ d * x.s ^ 5 := by positivity
    linarith [h2 x h]
  exact (N_add x _ _).trans ((add_le_add (h1 x h) (N_mul_le x t (le_refl x.Y))).trans (le_of_eq (by ring)))

end DiagonalSecond
