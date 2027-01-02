module

public import Review.DiagonalSecondProof.Types

@[expose] public section

/-! # Weighted products of two and three entries of the resolvent -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- Σ_i w_i B_ij B_ik. -/
def PP (x : Ctx) (a b : ℝ) (j k : x.V) : PowerSeries ℝ := ∑ i, ty x a b i • (x.B i j * x.B i k)

/-- Σ_i w_i B_ij^2 B_ik. -/
def GG (x : Ctx) (a b : ℝ) (j k : x.V) : PowerSeries ℝ := ∑ i, ty x a b i • (x.B i j * x.B i j * x.B i k)

/-- The error in B^2 = p z B + q z^2 χ. -/
def Er (x : Ctx) (i j : x.V) : PowerSeries ℝ := (mo (x.S i j) 1 + x.B i j) * Rem x 1 i j - x.p • (mo 1 1 * Rem x 1 i j)

theorem sqB (h : Ok A x) (i j : x.V) : x.B i j * x.B i j = x.p • (mo 1 1 * x.B i j) + χ x j i • mo x.q 2 + Er x i j := by
  have e1 : mo (x.S i j) 1 * mo (x.S i j) 1 = x.p • (mo 1 1 * mo (x.S i j) 1) + χ x j i • mo x.q 2 := by
    rw [mo_mul, mo_mul, mo_smul, mo_smul, mo_add]; congr 1; rw [← sq, sqS h]; ring
  have e2 : x.B i j = mo (x.S i j) 1 + Rem x 1 i j := B_split i j
  rw [Er, e2]
  simp only [mul_add, smul_add, add_mul]
  rw [e1, mul_comm (Rem x 1 i j) (mo (x.S i j) 1)]; abel

theorem N_moS (h : Ok A x) (i j : x.V) : x.N (mo (x.S i j) 1) ≤ 4 * A * x.s ^ 2 := by
  refine (N_mo x _ _).trans ?_; have := S_ent h i j; linarith

theorem Er_le (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i j : x.V, x.N (Er x i j) ≤ c * x.s ^ 2 * x.N (Rem x 1 i j) := by
  refine ⟨|4 * A| + |CC A| + 4 * |A|, by positivity, fun x h i j => ?_⟩
  have hA := h.A1; have hC := h.C1; have hs := h.s0
  have r0 := N0 x (Rem x 1 i j)
  rw [abs_of_nonneg (by linarith : 0 ≤ 4 * A), abs_of_nonneg (by linarith : 0 ≤ CC A), abs_of_nonneg (by linarith : 0 ≤ A)]
  have h1 := N_mul_le x ((N_add x _ _).trans (add_le_add (N_moS h i j) (B_ent h i j))) (le_refl (x.N (Rem x 1 i j)))
  have h2 : x.N (x.p • (mo 1 1 * Rem x 1 i j)) ≤ A * x.s ^ 2 * (4 * x.N (Rem x 1 i j)) := by
    rw [N_smul]
    refine mul_le_mul (p_le h) (N_mul_le x ((N_mo x _ _).trans (by norm_num)) le_rfl) (N0 x _) (by positivity)
  refine (N_sub x _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

/-- Row sums of the weighted products. -/
theorem wprod (a b : ℝ) {u v : ℝ} (h : Ok A x) (f g : x.V → x.V → PowerSeries ℝ) (j : x.V) (hf : ∑ i, x.N (f i j) ≤ u)
    (hg : ∀ i, ∑ k, x.N (g i k) ≤ v) (v0 : 0 ≤ v) :
    ∑ k, x.N (∑ i, ty x a b i • (f i j * g i k)) ≤ (|a| + |b|) * (u * v) := by
  have h1 : ∀ k ∈ univ, x.N (∑ i, ty x a b i • (f i j * g i k)) ≤ ∑ i, (|a| + |b|) * (x.N (f i j) * x.N (g i k)) := fun k _ => by
    refine (N_sum x _ _).trans (sum_le_sum fun i _ => ?_)
    rw [N_smul]
    exact mul_le_mul (ty_le a b i) (N_mul x _ _) (N0 x _) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ i, x.N (f i j) * v := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (N0 x _)
    _ ≤ u * v := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hf v0

theorem PP_split (a b : ℝ) (j k : x.V) : PP x a b j k = mo (∑ i, ty x a b i * (x.S i j * x.S i k)) 2 +
    ∑ i, ty x a b i • (mo (x.S i j) 1 * Rem x 1 i k) + ∑ i, ty x a b i • (Rem x 1 i j * x.B i k) := by
  rw [PP, ← mo_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mo_smul, ← smul_add, ← smul_add]
  congr 1
  nth_rw 1 [B_split i j]
  rw [add_mul]
  nth_rw 1 [B_split i k]
  rw [mul_add, mo_mul]

theorem moS_l1 (h : Ok A x) (j : x.V) : ∑ i, x.N (mo (x.S i j) 1) ≤ 8 * A := by
  refine (sum_le_sum fun i _ => N_moS h i j).trans ?_
  rw [card_V h]
  have := h.ns
  calc _ = 8 * A * (x.n * x.s ^ 2) := by ring
    _ ≤ _ := by rw [this, mul_one]

theorem PP_row (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, ∀ j : x.V, ∑ k, x.N (PP x a b j k) ≤ c * (|a| + |b|) * x.s := by
  obtain ⟨c1, c10, h1⟩ := Rem_l1 A 1
  refine ⟨16 * √(2 * A ^ 4) + 8 * |A| * c1 + c1 * |CC A|, by positivity, fun x h a b j => ?_⟩
  have hA := h.A1; have hC := h.C1; have hs := h.s0
  have r1 : ∀ i, ∑ k, x.N (Rem x 1 i k) ≤ c1 * x.s := fun i => by simpa using h1 x h i
  have r2 : ∑ i, x.N (Rem x 1 i j) ≤ c1 * x.s := by simp only [fun i => Rem_sym h 1 i j]; exact r1 j
  set W := |a| + |b| with hW
  have W0 : 0 ≤ W := by positivity
  have t2 := wprod a b h (fun i j => mo (x.S i j) 1) (Rem x 1) j (moS_l1 h j) r1 (by positivity)
  have t3 := wprod a b h (Rem x 1) x.B j r2 (B_row h) (by linarith)
  have t1 : ∑ k, x.N (mo (∑ i, ty x a b i * (x.S i j * x.S i k)) 2) ≤ 16 * (√(2 * A ^ 4) * W * x.s) := by
    refine (sum_le_sum fun k _ => N_mo x _ _).trans ?_
    rw [← sum_mul]
    have q : ∀ j, ∑ k, (∑ i, ty x a b i * (x.S i j * x.S i k)) ^ 2 ≤ (W ^ 2 * A ^ 4) * x.s ^ (2 * 1 + 2) := by
      intro j
      have q1 := blk_op h.good fun i => ty x a b i * x.S i j
      have q2 : ∀ k, ∑ i, ty x a b i * (x.S i j * x.S i k) = ∑ i, blk x.T k i * (ty x a b i * x.S i j) := fun k =>
        sum_congr rfl fun i _ => by rw [show blk x.T k i = x.S i k from blk_symm x.T k i]; ring
      simp only [q2]
      refine q1.trans ?_
      have q3 : ∑ i, (ty x a b i * x.S i j) ^ 2 ≤ W ^ 2 * (A * x.s) ^ 2 := by
        have := S_row h j
        calc _ ≤ ∑ i, W ^ 2 * x.S j i ^ 2 := sum_le_sum fun i _ => by
              rw [mul_pow, S_sym i j]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ty_le a b i) 2
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left this (by positivity)
      calc _ ≤ (A * x.s) ^ 2 * (W ^ 2 * (A * x.s) ^ 2) := mul_le_mul_of_nonneg_left q3 (by positivity)
        _ = _ := by ring
    have := l1_of_l2 h (fun j k => ∑ i, ty x a b i * (x.S i j * x.S i k)) (by positivity) q j
    rw [show 2 * (W ^ 2 * A ^ 4) = (2 * A ^ 4) * W ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq W0, pow_one] at this
    linarith
  have e : ∑ k, x.N (PP x a b j k) ≤ ∑ k, x.N (mo (∑ i, ty x a b i * (x.S i j * x.S i k)) 2) +
      ∑ k, x.N (∑ i, ty x a b i • (mo (x.S i j) 1 * Rem x 1 i k)) + ∑ k, x.N (∑ i, ty x a b i • (Rem x 1 i j * x.B i k)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by rw [PP_split]; exact (N_add x _ _).trans (add_le_add (N_add x _ _) le_rfl)
  rw [abs_of_nonneg (by linarith : 0 ≤ A), abs_of_nonneg (by linarith : 0 ≤ CC A)]
  refine e.trans ((add_le_add (add_le_add t1 t2) t3).trans (le_of_eq (by ring)))

theorem PP_ent (h : Ok A x) (a b : ℝ) (j k : x.V) : x.N (PP x a b j k) ≤ CC A ^ 2 * (|a| + |b|) * x.s ^ 2 := by
  have hC := h.C1; have hs := h.s0
  refine (N_sum x _ _).trans ?_
  calc _ ≤ ∑ i, (|a| + |b|) * (x.N (x.B i j) * (CC A * x.s ^ 2)) := sum_le_sum fun i _ => by
        rw [N_smul]
        exact mul_le_mul (ty_le a b i) (N_mul_le x le_rfl (B_ent h i k)) (N0 x _) (by positivity)
    _ = (|a| + |b|) * ((∑ i, x.N (x.B i j)) * (CC A * x.s ^ 2)) := by rw [← mul_sum, sum_mul]
    _ ≤ (|a| + |b|) * (CC A * (CC A * x.s ^ 2)) := by have := B_col h j; gcongr
    _ = _ := by ring

theorem Er_l1 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ j : x.V, ∑ i, x.N (Er x i j) ≤ c * x.s ^ 3 := by
  obtain ⟨c1, c10, h1⟩ := Rem_l1 A 1
  obtain ⟨c2, c20, h2⟩ := Er_le A
  refine ⟨c2 * c1, by positivity, fun x h j => ?_⟩
  have hs := h.s0
  refine (sum_le_sum fun i _ => h2 x h i j).trans ?_
  rw [← mul_sum]
  have : ∑ i, x.N (Rem x 1 i j) ≤ c1 * x.s := by simp only [fun i => Rem_sym h 1 i j]; simpa using h1 x h j
  calc _ ≤ c2 * x.s ^ 2 * (c1 * x.s) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- χ_ij as a weight in i, times w. -/
theorem χ_ty (a b : ℝ) (j i : x.V) : ty x a b i * χ x j i =
    ty x (a * Sum.elim (fun _ => 0) (fun _ => 1) j) (b * Sum.elim (fun i => act x.m i) (fun _ => 0) j) i := ty_mul _ _ _ _ _

theorem GG_split (h : Ok A x) (a b : ℝ) (j k : x.V) :
    GG x a b j k = x.p • (mo 1 1 * PP x a b j k) + ∑ i, ty x a b i • (Er x i j * x.B i k) := by
  have z : ∑ i, (ty x a b i * χ x j i) • x.B i k = 0 := by
    simp only [χ_ty, fun i => B_sym h i k]; exact B_ker h _ _ k
  have e : ∀ i, ty x a b i • (x.B i j * x.B i j * x.B i k) = x.p • (mo 1 1 * (ty x a b i • (x.B i j * x.B i k))) +
      mo x.q 2 * ((ty x a b i * χ x j i) • x.B i k) + ty x a b i • (Er x i j * x.B i k) := fun i => by
    rw [sqB h]
    simp only [add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    rw [mul_comm x.p]
  rw [GG, PP]
  simp only [e, sum_add_distrib, ← mul_sum, ← smul_sum]
  rw [z, mul_zero, add_zero]

theorem GG_row (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, ∀ j : x.V, ∑ k, x.N (GG x a b j k) ≤ c * (|a| + |b|) * x.s ^ 3 := by
  obtain ⟨c1, c10, h1⟩ := PP_row A
  obtain ⟨c2, c20, h2⟩ := Er_l1 A
  refine ⟨4 * |A| * c1 + c2 * |CC A|, by positivity, fun x h a b j => ?_⟩
  have hA := h.A1; have hC := h.C1; have hs := h.s0
  have t := wprod a b h (Er x) x.B j (h2 x h j) (B_row h) (by linarith)
  have e : ∑ k, x.N (GG x a b j k) ≤ ∑ k, A * x.s ^ 2 * (4 * x.N (PP x a b j k)) + ∑ k, x.N (∑ i, ty x a b i • (Er x i j * x.B i k)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [GG_split h]
    refine (N_add x _ _).trans (add_le_add ?_ le_rfl)
    rw [N_smul]
    exact mul_le_mul (p_le h) (N_mul_le x ((N_mo x _ _).trans (by norm_num)) le_rfl) (N0 x _) (by positivity)
  rw [← mul_sum, ← mul_sum] at e
  rw [abs_of_nonneg (by linarith : 0 ≤ A), abs_of_nonneg (by linarith : 0 ≤ CC A)]
  refine e.trans ?_
  have := h1 x h a b j
  calc _ ≤ A * x.s ^ 2 * (4 * (c1 * (|a| + |b|) * x.s)) + (|a| + |b|) * (c2 * x.s ^ 3 * CC A) := by gcongr
    _ = _ := by ring

/-- The leading part of the diagonal of PP. -/
def pa (x : Ctx) (b : ℝ) : ℝ := b * (x.α / x.n)
def pb (x : Ctx) (a : ℝ) : ℝ := a * (x.α * x.m / x.n ^ 2)

theorem PP_diag (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, ∀ j : x.V,
    x.N (PP x a b j j - ty x (pa x b) (pb x a) j • mo 1 2) ≤ c * (|a| + |b|) * x.s ^ 4 := by
  obtain ⟨c1, c10, h1⟩ := Rem_row A 1
  obtain ⟨c2, c20, h2⟩ := Rem_row A 2
  refine ⟨8 * |A| * √c2 + c1, by positivity, fun x h a b j => ?_⟩
  have hA := h.A1; have hC := h.C1; have hs := h.s0
  have r1 : ∑ i, x.N (Rem x 1 i j) ^ 2 ≤ c1 * x.s ^ 4 := by simp only [fun i => Rem_sym h 1 i j]; simpa using h1 x h j
  have r2 : ∑ i, x.N (Rem x 2 i j) ^ 2 ≤ c2 * x.s ^ 6 := by simp only [fun i => Rem_sym h 2 i j]; simpa using h2 x h j
  have e0 : ty x (pa x b) (pb x a) j • mo 1 2 = mo (∑ i, ty x a b i * (x.S i j * x.S i j)) 2 := by
    rw [mo_smul, mul_one]; congr 1
    rw [pa, pb, ← S_wsq h]; exact sum_congr rfl fun i _ => by ring
  have e1 : ∀ i, x.B i j * x.B i j = mo (x.S i j * x.S i j) 2 + 2 * (mo (x.S i j) 1 * Rem x 2 i j) + Rem x 1 i j * Rem x 1 i j := by
    intro i
    have z : mo (x.S i j) 1 * Rem x 1 i j = mo (x.S i j) 1 * Rem x 2 i j := by
      by_cases hs : same i j
      · have : x.S i j = 0 := by simpa using par_same (x := x) 0 hs
        rw [this, mo_zero]; simp
      · rw [Rem_cross hs 0]
    rw [B_split, ← z, show mo (x.S i j * x.S i j) 2 = mo (x.S i j) 1 * mo (x.S i j) 1 by rw [mo_mul]]; ring
  have e2 : PP x a b j j - ty x (pa x b) (pb x a) j • mo 1 2 =
      ∑ i, ty x a b i • (2 * (mo (x.S i j) 1 * Rem x 2 i j) + Rem x 1 i j * Rem x 1 i j) := by
    rw [e0, PP, ← mo_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [e1, ← mo_smul (ty x a b i)]; module
  rw [e2]
  refine (N_sum x _ _).trans ?_
  have b1 : ∀ i ∈ univ, x.N (ty x a b i • (2 * (mo (x.S i j) 1 * Rem x 2 i j) + Rem x 1 i j * Rem x 1 i j)) ≤
      (|a| + |b|) * (8 * (|x.S i j| * x.N (Rem x 2 i j)) + x.N (Rem x 1 i j) ^ 2) := fun i _ => by
    rw [N_smul]
    refine mul_le_mul (ty_le a b i) ((N_add x _ _).trans (add_le_add ?_ ((N_mul x _ _).trans (le_of_eq (sq _).symm)))) (N0 x _) (by positivity)
    have := N_nat x 2 (mo (x.S i j) 1 * Rem x 2 i j)
    push_cast at this
    rw [this]
    have := N_mul_le x (N_mo x (x.S i j) 1) (le_refl (x.N (Rem x 2 i j)))
    linarith
  refine (sum_le_sum b1).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have cs : ∑ i, |x.S i j| * x.N (Rem x 2 i j) ≤ A * √c2 * x.s ^ 4 := by
    refine (abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => (le_abs_self _).trans h)
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have s1 : ∑ i, |x.S i j| ^ 2 ≤ (A * x.s) ^ 2 := by simp only [sq_abs, fun i => S_sym (x := x) i j]; exact S_row h j
    calc _ ≤ (A * x.s) ^ 2 * (c2 * x.s ^ 6) := mul_le_mul s1 r2 (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt c20]; ring
  rw [abs_of_nonneg (by linarith : 0 ≤ A)]
  calc _ ≤ (|a| + |b|) * (8 * (A * √c2 * x.s ^ 4) + c1 * x.s ^ 4) := by gcongr
    _ = _ := by ring

end DiagonalSecond
