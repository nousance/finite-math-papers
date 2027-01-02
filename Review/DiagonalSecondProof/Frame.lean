module

public import Review.DiagonalLogProof.Cubic
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Second order: the frame

A context is a table with |T_ij| ≤ A/n, |T| ≤ A/√n and two values in the active rows, and a degree K with 512 C^3 K ≤ n.
All bounds are of the form c s^k with s = 1/√n and c depending on A only. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

/-- The data. -/
structure Ctx where
  n : ℕ
  m : ℕ
  K : ℕ
  T : Matrix (Fin n) (Fin n) ℝ
  α : ℝ

/-- The bound for the resolvent. -/
def CC (A : ℝ) : ℝ := 4 * A + 64 * A ^ 2 + 1

abbrev Ctx.V (x : Ctx) : Type := Fin x.n ⊕ Fin x.n

/-- 1/√n. -/
def Ctx.s (x : Ctx) : ℝ := 1 / √x.n

/-- S. -/
def Ctx.S (x : Ctx) : Matrix x.V x.V ℝ := blk x.T

/-- The norm with λ = 4 up to degree K. -/
def Ctx.N (x : Ctx) (f : PowerSeries ℝ) : ℝ := nrm x.K 4 f

abbrev Ctx.B (x : Ctx) (i j : x.V) : PowerSeries ℝ := DiagonalExpansion.B x.S i j
abbrev Ctx.M (x : Ctx) (a : x.V →₀ ℕ) : PowerSeries ℝ := DiagonalExpansion.M x.S a
abbrev Ctx.U (x : Ctx) (a : x.V →₀ ℕ) (j : x.V) : PowerSeries ℝ := DiagonalExpansion.U x.S a j
def Ctx.Y (x : Ctx) : ℝ := x.N (x.M 0)

/-- The hypotheses. -/
structure Ok (A : ℝ) (x : Ctx) : Prop where
  A1 : 1 ≤ A
  good : Good x.T x.m A (A * x.s)
  bin : Bin x.T x.m x.α
  α0 : 0 ≤ x.α
  αA : x.α ≤ A
  small : 32 * A * x.s ≤ 1
  deg : 512 * CC A ^ 3 * x.K ≤ x.n

variable {A : ℝ} {x : Ctx}

theorem Ok.n0 (h : Ok A x) : (0 : ℝ) < x.n := by exact_mod_cast h.good.n1
theorem Ok.s0 (h : Ok A x) : 0 < x.s := by have := h.n0; rw [Ctx.s]; positivity
theorem Ok.ns (h : Ok A x) : (x.n : ℝ) * x.s ^ 2 = 1 := by
  have := h.n0; rw [Ctx.s, div_pow, Real.sq_sqrt this.le]; field_simp
theorem Ok.inv (h : Ok A x) : 1 / (x.n : ℝ) = x.s ^ 2 := by
  have := h.n0; rw [Ctx.s, div_pow, Real.sq_sqrt this.le, one_pow]
theorem Ok.s1 (h : Ok A x) : x.s ≤ 1 := by
  have h1 := h.small; have h2 := h.A1; have h3 := h.s0; nlinarith
theorem Ok.C1 (h : Ok A x) : 1 ≤ CC A := by have := h.A1; rw [CC]; nlinarith [sq_nonneg A]

theorem Ok.sm (h : Ok A x) : Small x.S x.K 4 (CC A) x.n (wt x.T x.m) := by
  have h1 := h.small; have h2 := h.A1; have h3 := h.s0
  have lr : 4 * (A * x.s) < 1 := by nlinarith
  have p := pre h.good (l := 4) (by norm_num) lr x.K
  have hc : cst A (A * x.s) 4 ≤ CC A := by
    rw [cst, CC]
    have : 2 * A ^ 2 * 4 ^ 2 / (1 - 4 * (A * x.s)) ≤ 64 * A ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg A]
    linarith
  have hn := h.n0
  refine ⟨⟨p.l0, h.C1, p.N0, p.sym, p.row, p.κ0, p.κ1, fun i j => (p.ent i j).trans (by gcongr),
    fun i => (p.sum i).trans (mul_le_mul_of_nonneg_right hc (p.κ0 i)),
    fun i => (p.dia i).trans ?_⟩, h.deg⟩
  have := p.κ0 i; gcongr

/-! ## The norm -/

theorem N0 (x : Ctx) (f : PowerSeries ℝ) : 0 ≤ x.N f := nrm_nonneg (by norm_num) f
theorem N_add (x : Ctx) (f g : PowerSeries ℝ) : x.N (f + g) ≤ x.N f + x.N g := nrm_add (by norm_num) f g
theorem N_sub (x : Ctx) (f g : PowerSeries ℝ) : x.N (f - g) ≤ x.N f + x.N g := nrm_sub (by norm_num) f g
theorem N_neg (x : Ctx) (f : PowerSeries ℝ) : x.N (-f) = x.N f := nrm_neg f
theorem N_mul (x : Ctx) (f g : PowerSeries ℝ) : x.N (f * g) ≤ x.N f * x.N g := nrm_mul (by norm_num) f g
theorem N_smul (x : Ctx) (c : ℝ) (f : PowerSeries ℝ) : x.N (c • f) = |c| * x.N f := nrm_smul c f
theorem N_sum (x : Ctx) {ι : Type*} (t : Finset ι) (f : ι → PowerSeries ℝ) : x.N (∑ i ∈ t, f i) ≤ ∑ i ∈ t, x.N (f i) :=
  nrm_sum (by norm_num) t f
theorem N_zero (x : Ctx) : x.N 0 = 0 := nrm_zero
theorem Y0 (x : Ctx) : 0 ≤ x.Y := N0 x _

/-- A constant that depends on A only. -/
theorem N_mul_le (x : Ctx) {f g : PowerSeries ℝ} {a b : ℝ} (hf : x.N f ≤ a) (hg : x.N g ≤ b) : x.N (f * g) ≤ a * b :=
  (N_mul x f g).trans (mul_le_mul hf hg (N0 x g) ((N0 x f).trans hf))

theorem N_nat (x : Ctx) (k : ℕ) (f : PowerSeries ℝ) : x.N ((k : PowerSeries ℝ) * f) = k * x.N f := nrm_nat k f

/-- Sums of products with one factor in l^1 and the other bounded. -/
theorem N_sum_mul (x : Ctx) {ι : Type*} [Fintype ι] (f g : ι → PowerSeries ℝ) {b : ℝ} (hg : ∀ i, x.N (g i) ≤ b) :
    x.N (∑ i, f i * g i) ≤ (∑ i, x.N (f i)) * b := by
  refine (N_sum x _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => (N_mul x _ _).trans (mul_le_mul_of_nonneg_left (hg i) (N0 x _))

theorem N_sum_mul2 (x : Ctx) {ι κ : Type*} [Fintype ι] [Fintype κ] (f g : ι → κ → PowerSeries ℝ) {b : ℝ} (hg : ∀ i j, x.N (g i j) ≤ b) :
    x.N (∑ i, ∑ j, f i j * g i j) ≤ (∑ i, ∑ j, x.N (f i j)) * b := by
  refine (N_sum x _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => N_sum_mul x _ _ (hg i)

/-! ## Entries and sizes -/

theorem B_ent (h : Ok A x) (i j : x.V) : x.N (x.B i j) ≤ CC A * x.s ^ 2 := by
  have := h.sm.ent i j; rw [div_eq_mul_one_div, h.inv] at this; exact this

theorem B_row (h : Ok A x) (i : x.V) : ∑ j, x.N (x.B i j) ≤ CC A :=
  (h.sm.sum i).trans (by have := h.sm.κ1 i; have := h.C1; nlinarith)

theorem B_sym (h : Ok A x) (i j : x.V) : x.B i j = x.B j i := B_symm x.S h.sm.sym i j

theorem B_col (h : Ok A x) (j : x.V) : ∑ i, x.N (x.B i j) ≤ CC A := by
  simp only [fun i => B_sym h i j]; exact B_row h j

theorem g_pow (h : Ok A x) (a : ℕ) : g (CC A) x.n a = (∏ b ∈ range a, √(4 * CC A * (b + 1 : ℕ))) * x.s ^ a := by
  have hC := h.C1
  rw [g, ← prod_const_card_range a x.s, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  rw [DiagonalExpansion.x, Ctx.s, Real.sqrt_div (by positivity)]; ring
where
  prod_const_card_range (a : ℕ) (s : ℝ) : ∏ _b ∈ range a, s = s ^ a := by simp

/-- The size of M_a and U_{a,j} for |a| = d. -/
theorem size (A : ℝ) (d : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a : x.V →₀ ℕ, a.degree = d →
    x.N (x.M a) ≤ c * x.s ^ (2 * ((d + 1) / 2)) * x.Y ∧ ∀ j, x.N (x.U a j) ≤ c * x.s ^ (2 * ((d + 1) / 2)) * x.Y := by
  have even : ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a : x.V →₀ ℕ, a.degree = 2 * k →
      x.N (x.M a) ≤ c * x.s ^ (2 * k) * x.Y ∧ ∀ j, x.N (x.U a j) ≤ c * x.s ^ (2 * k) * x.Y := by
    intro k
    refine ⟨2 * ∏ b ∈ range (2 * k), √(4 * CC A * (b + 1 : ℕ)), by positivity, fun x h a ha => ?_⟩
    have h1 := max_principle h.sm a
    have h2 := fun j => max_U h.sm a j
    rw [ha, g_pow h] at h1
    simp only [ha, g_pow h] at h2
    have hY := Y0 x
    have hs := h.s0
    refine ⟨h1.trans ?_, fun j => (h2 j).trans (le_of_eq (by rw [Ctx.Y, Ctx.N]; ring))⟩
    have : 0 ≤ (∏ b ∈ range (2 * k), √(4 * CC A * (b + 1 : ℕ))) * x.s ^ (2 * k) * x.Y := by positivity
    rw [show nrm x.K 4 (DiagonalExpansion.M x.S 0) = x.Y from rfl]; linarith
  have odd : ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a : x.V →₀ ℕ, a.degree = 2 * k + 1 →
      x.N (x.M a) ≤ c * x.s ^ (2 * k + 2) * x.Y ∧ ∀ j, x.N (x.U a j) ≤ c * x.s ^ (2 * k + 2) * x.Y := by
    intro k
    induction k with
    | zero =>
      obtain ⟨c, c0, hc⟩ := even 1
      have hC : ∀ {x}, Ok A x → 0 ≤ CC A := fun h => by linarith [h.C1]
      refine ⟨|CC A| * c + c, by positivity, fun x h a ha => ?_⟩
      have hY := Y0 x; have hs := h.s0
      obtain ⟨b, i, e, hd⟩ := split a (by omega)
      have b0 : b = 0 := by rw [← Finsupp.degree_eq_zero_iff]; omega
      have h1 := rec_nrm h.sm b i (u := 0) (w := c * x.s ^ 2 * x.Y) (fun j hj => by rw [b0] at hj; simp at hj)
        (fun j => (hc x h _ (by rw [b0]; simp)).2 j)
      have h2 : x.N (x.M a) ≤ |CC A| * c * x.s ^ 2 * x.Y := by
        rw [e]
        refine h1.trans ?_
        rw [mul_zero, zero_add, abs_of_nonneg (hC h)]
        calc _ ≤ CC A * (c * x.s ^ 2 * x.Y) := mul_le_mul_of_nonneg_right (B_row h i) (by positivity)
          _ = _ := by ring
      have t0 : 0 ≤ c * x.s ^ 2 * x.Y := by positivity
      have e1 : (|CC A| * c + c) * x.s ^ (2 * 0 + 2) * x.Y = |CC A| * c * x.s ^ 2 * x.Y + c * x.s ^ 2 * x.Y := by ring
      rw [e1]
      refine ⟨by linarith, fun j => ?_⟩
      have h3 := (hc x h (a + single j 1) (by rw [map_add]; simp [ha])).2 j
      have h4 := N_sub x (x.M a) (x.U (a + single j 1) j)
      rw [← U_eq] at h4
      simp only [mul_one] at h3
      exact h4.trans (by linarith)
    | succ k ih =>
      obtain ⟨c, c0, hc⟩ := even (k + 2)
      obtain ⟨d, d0, hd'⟩ := ih
      refine ⟨|CC A| * (2 * k + 2) * d + |CC A| * c + c, by positivity, fun x h a ha => ?_⟩
      have hC : 0 ≤ CC A := by linarith [h.C1]
      have hY := Y0 x; have hs := h.s0
      obtain ⟨b, i, e, hd⟩ := split a (by omega)
      have h1 := rec_nrm h.sm b i (u := d * x.s ^ (2 * k + 2) * x.Y) (w := c * x.s ^ (2 * (k + 2)) * x.Y)
        (fun j hj => (hd' x h _ (by rw [deg_sub h.sm b j hj]; omega)).1)
        (fun j => (hc x h _ (by rw [map_add]; simp; omega)).2 j)
      have h5 : ∑ j, nrm x.K 4 (DiagonalExpansion.B x.S i j) * b j ≤ CC A * (2 * k + 2) * x.s ^ 2 := by
        refine (ent_sum h.sm b i).trans (le_of_eq ?_)
        rw [show b.degree = 2 * k + 2 by omega, div_eq_mul_one_div, h.inv]; push_cast; ring
      have h2 : x.N (x.M a) ≤ (|CC A| * (2 * k + 2) * d + |CC A| * c) * x.s ^ (2 * k + 4) * x.Y := by
        rw [e]
        refine h1.trans ?_
        rw [abs_of_nonneg hC]
        calc _ ≤ CC A * (2 * k + 2) * x.s ^ 2 * (d * x.s ^ (2 * k + 2) * x.Y) + CC A * (c * x.s ^ (2 * (k + 2)) * x.Y) :=
              add_le_add (mul_le_mul_of_nonneg_right h5 (by positivity)) (mul_le_mul_of_nonneg_right (B_row h i) (by positivity))
          _ = _ := by ring
      have t0 : 0 ≤ c * x.s ^ (2 * k + 4) * x.Y := by positivity
      have e1 : (|CC A| * (2 * k + 2) * d + |CC A| * c + c) * x.s ^ (2 * (k + 1) + 2) * x.Y =
        (|CC A| * (2 * k + 2) * d + |CC A| * c) * x.s ^ (2 * k + 4) * x.Y + c * x.s ^ (2 * k + 4) * x.Y := by ring
      rw [e1]
      refine ⟨by linarith, fun j => ?_⟩
      have h3 := (hc x h (a + single j 1) (by rw [map_add]; simp [ha]; omega)).2 j
      have h4 := N_sub x (x.M a) (x.U (a + single j 1) j)
      rw [← U_eq] at h4
      rw [show 2 * (k + 2) = 2 * k + 4 by ring] at h3
      exact h4.trans (by linarith)
  rcases Nat.even_or_odd' d with ⟨k, hk | hk⟩
  · obtain ⟨c, c0, hc⟩ := even k
    refine ⟨c, c0, fun x h a ha => ?_⟩
    rw [show 2 * ((d + 1) / 2) = 2 * k by omega]; exact hc x h a (by omega)
  · obtain ⟨c, c0, hc⟩ := odd k
    refine ⟨c, c0, fun x h a ha => ?_⟩
    rw [show 2 * ((d + 1) / 2) = 2 * k + 2 by omega]; exact hc x h a (by omega)

end DiagonalSecond
