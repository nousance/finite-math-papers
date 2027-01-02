module

public import Review.DiagonalExpansionProof.Hierarchy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The maximum principle

If the entries of B have norm at most C / N and its row sums at most C, then |M_α| ≤ g(|α|) |F| with g(a) ~ (a / N)^(a/2),
as long as 512 C^3 K ≤ N. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open Finsupp (single single_add)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The hypotheses on the resolvent. -/
structure Pre (Q : Matrix V V ℝ) (K : ℕ) (l C N : ℝ) (κ : V → ℝ) : Prop where
  l0 : 0 ≤ l
  C1 : 1 ≤ C
  N0 : 0 < N
  sym : ∀ i j, Q i j = Q j i
  row : ∀ i, ∑ j, Q i j = 0
  κ0 : ∀ i, 0 ≤ κ i
  κ1 : ∀ i, κ i ≤ 1
  ent : ∀ i j, nrm K l (B Q i j) ≤ C / N
  sum : ∀ i, ∑ j, nrm K l (B Q i j) ≤ C * κ i
  dia : ∀ i, nrm K l (B Q i i) ≤ C * κ i / N

theorem Pre.C0 {Q : Matrix V V ℝ} {K : ℕ} {l C N : ℝ} {κ : V → ℝ} (H : Pre Q K l C N κ) : 0 < C := by linarith [H.C1]

/-- The hypotheses together with the bound for the degree. -/
structure Small (Q : Matrix V V ℝ) (K : ℕ) (l C N : ℝ) (κ : V → ℝ) : Prop extends Pre Q K l C N κ where
  deg : 512 * C ^ 3 * K ≤ N

theorem nadd2 {K : ℕ} {l : ℝ} (h0 : 0 ≤ l) {p q : PowerSeries ℝ} {a b : ℝ} (hp : nrm K l p ≤ a) (hq : nrm K l q ≤ b) :
    nrm K l (p + q) ≤ a + b :=
  (nrm_add h0 _ _).trans (add_le_add hp hq)

/-- The ratio of consecutive bounds. -/
def x (C N : ℝ) (b : ℕ) : ℝ := √(4 * C * b / N)

/-- The bound for degree a. -/
def g (C N : ℝ) (a : ℕ) : ℝ := ∏ b ∈ range a, x C N (b + 1)

theorem g_succ (C N : ℝ) (a : ℕ) : g C N (a + 1) = g C N a * x C N (a + 1) := prod_range_succ _ _

section
variable {Q : Matrix V V ℝ} {K : ℕ} {l C N : ℝ} {κ : V → ℝ} (H : Small Q K l C N κ)
include H

theorem Small.C0 : 0 < C := by linarith [H.C1]

theorem x_pos (b : ℕ) : 0 < x C N (b + 1) := by
  have := H.C0; have := H.N0
  exact Real.sqrt_pos.mpr (by positivity)

theorem g_pos (a : ℕ) : 0 < g C N a := prod_pos fun b _ => x_pos H b

theorem x_le (b : ℕ) (hb : b ≤ 2 * K) : x C N b ≤ 1 / (8 * C) := by
  have h1 := H.C0; have h2 := H.N0
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h2, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  have h3 : (b : ℝ) ≤ 2 * K := by exact_mod_cast hb
  have h4 : 256 * C ^ 3 * b ≤ 256 * C ^ 3 * (2 * K) := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith [H.deg]

theorem inv_C : C * (1 / (8 * C)) = 1 / 8 := by have := H.C0; field_simp

theorem inv_le : 1 / (8 * C) ≤ 1 / 8 := by
  have := H.C1; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- α_j M_{α-j} is paid by two steps. -/
theorem two_steps (a : ℕ) : C / N * a * g C N (a - 1) ≤ 1 / 4 * g C N (a + 1) := by
  have h1 := H.C0; have h2 := H.N0
  cases a with
  | zero => simpa using (g_pos H 1).le
  | succ a =>
    rw [Nat.add_sub_cancel, g_succ, g_succ, mul_assoc, ← mul_assoc (1 / 4)]
    have h3 : 4 * C * ((a + 1 : ℕ) : ℝ) / N ≤ x C N (a + 1) * x C N (a + 1 + 1) := by
      have h4 : x C N (a + 1) ≤ x C N (a + 1 + 1) := by
        apply Real.sqrt_le_sqrt
        gcongr; omega
      calc _ = x C N (a + 1) * x C N (a + 1) := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (x_pos H a).le
    have h5 := mul_le_mul_of_nonneg_left h3 (g_pos H a).le
    calc _ = 1 / 4 * (g C N a * (4 * C * ((a + 1 : ℕ) : ℝ) / N)) := by ring
      _ ≤ 1 / 4 * (g C N a * (x C N (a + 1) * x C N (a + 1 + 1))) := mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = _ := by ring

theorem nrm_M_zero (a : V →₀ ℕ) (h : 2 * K < a.degree) : nrm K l (M Q a) = 0 :=
  nrm_eq_zero fun k hk => coeff_zero_M Q H.sym k a (by omega)

theorem nrm_U_zero (a : V →₀ ℕ) (j : V) (h : 2 * K < a.degree) : nrm K l (U Q a j) = 0 :=
  nrm_eq_zero fun k hk => coeff_zero_U Q H.sym k a j (by omega)

/-- U is at most twice the bound of M, along α, α + j, α + 2j, ... -/
theorem U_chain {Y : ℝ} (hY : 0 ≤ Y) (j : V) (t : ℕ) : ∀ a : V →₀ ℕ, 2 * K + 1 ≤ a.degree + t →
    (∀ s, nrm K l (M Q (a + single j s)) ≤ g C N (a.degree + s) * Y) → nrm K l (U Q a j) ≤ 2 * g C N a.degree * Y := by
  induction t with
  | zero =>
    intro a h _
    rw [nrm_U_zero H a j (by omega)]
    have := g_pos H a.degree; positivity
  | succ t ih =>
    intro a h hM
    have hd : (a + single j 1).degree = a.degree + 1 := by rw [map_add]; simp
    have g0 := g_pos H a.degree
    have h1 : nrm K l (M Q a) ≤ g C N a.degree * Y := by simpa using hM 0
    have h2 : nrm K l (U Q (a + single j 1) j) ≤ g C N a.degree * Y := by
      rcases le_or_gt (a.degree + 1) (2 * K) with h3 | h3
      · have h4 := ih (a + single j 1) (by omega) (fun s => by
          rw [add_assoc, ← single_add, hd, add_assoc]; exact hM (1 + s))
        rw [hd, g_succ] at h4
        have h5 := (x_le H _ h3).trans (inv_le H)
        have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg g0.le hY)
        nlinarith [mul_nonneg g0.le hY]
      · rw [nrm_U_zero H _ j (by omega)]; positivity
    rw [U_eq]
    have := nrm_sub (K := K) H.l0 (M Q a) (U Q (a + single j 1) j)
    linarith

theorem U_step {Y : ℝ} (hY : 0 ≤ Y) (hM : ∀ a, nrm K l (M Q a) ≤ g C N a.degree * Y) (a : V →₀ ℕ) (j : V) :
    nrm K l (U Q a j) ≤ 2 * g C N a.degree * Y :=
  U_chain H hY j (2 * K + 1) a (by omega) fun s => (hM _).trans (by rw [map_add]; simp)

/-- The same bound with the next smaller g. -/
theorem U_step' {Y : ℝ} (hY : 0 ≤ Y) (hM : ∀ a, nrm K l (M Q a) ≤ g C N a.degree * Y) (a : V →₀ ℕ) (j : V) :
    C * nrm K l (U Q (a + single j 2) j) ≤ 1 / 4 * g C N (a.degree + 1) * Y := by
  have hd : (a + single j 2).degree = a.degree + 1 + 1 := by rw [map_add]; simp
  have g0 := g_pos H (a.degree + 1)
  have hC := H.C0
  rcases le_or_gt (a.degree + 1 + 1) (2 * K) with h | h
  · have h1 := U_step H hY hM (a + single j 2) j
    rw [hd, g_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (x_le H _ h) hC.le
    rw [inv_C H] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg g0.le hY)
    calc _ ≤ C * (2 * (g C N (a.degree + 1) * x C N (a.degree + 1 + 1)) * Y) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = 2 * (g C N (a.degree + 1) * Y * (C * x C N (a.degree + 1 + 1))) := by ring
      _ ≤ 2 * (g C N (a.degree + 1) * Y * (1 / 8)) := by linarith
      _ = _ := by ring
  · rw [nrm_U_zero H _ j (by omega), mul_zero]; positivity

/-- The triangle inequality in the hierarchy. -/
theorem rec_nrm (a : V →₀ ℕ) (i : V) {u w : ℝ} (hu : ∀ j, a j ≠ 0 → nrm K l (M Q (a - single j 1)) ≤ u)
    (hw : ∀ j, nrm K l (U Q (a + single j 2) j) ≤ w) :
    nrm K l (M Q (a + single i 1)) ≤ (∑ j, nrm K l (B Q i j) * a j) * u + (∑ j, nrm K l (B Q i j)) * w := by
  rw [rec_M Q H.sym H.row, sum_mul, sum_mul, ← sum_add_distrib]
  refine (nrm_sum H.l0 _ _).trans (sum_le_sum fun j _ => ?_)
  refine (nrm_mul H.l0 _ _).trans ?_
  rw [mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (nrm_nonneg H.l0 _)
  refine (nrm_add H.l0 _ _).trans (add_le_add ?_ (hw j))
  rw [nrm_smul, abs_of_nonneg (by positivity)]
  by_cases h : a j = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hu j h) (by positivity)

theorem ent_sum (a : V →₀ ℕ) (i : V) : ∑ j, nrm K l (B Q i j) * a j ≤ C / N * a.degree := by
  have h1 := H.C0; have h2 := H.N0
  rw [Finsupp.degree_eq_sum]
  push_cast
  rw [mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (H.ent i j) (by positivity)

theorem deg_sub (a : V →₀ ℕ) (j : V) (h : a j ≠ 0) : (a - single j 1).degree = a.degree - 1 := by
  have h' : a = (a - single j 1) + single j 1 := by
    ext t; by_cases ht : j = t
    · subst ht; simp; omega
    · simp [Finsupp.single_apply, ht]
  have : a.degree = (a - single j 1).degree + 1 := by
    conv_lhs => rw [h']
    rw [map_add]; simp
  omega

/-- One step of the hierarchy improves the bound by a factor two. -/
theorem half {Y : ℝ} (hY : 0 ≤ Y) (hM : ∀ a, nrm K l (M Q a) ≤ g C N a.degree * Y) (a : V →₀ ℕ) (i : V) :
    nrm K l (M Q (a + single i 1)) ≤ 1 / 2 * g C N (a.degree + 1) * Y := by
  have hC := H.C0
  have g0 := g_pos H (a.degree + 1)
  have h1 := rec_nrm H a i (u := g C N (a.degree - 1) * Y) (w := 1 / 4 * g C N (a.degree + 1) * Y / C)
    (fun j hj => by rw [← deg_sub H a j hj]; exact hM _)
    (fun j => by rw [le_div_iff₀ hC, mul_comm]; exact U_step' H hY hM a j)
  have h2 := mul_le_mul_of_nonneg_right (ent_sum H a i) (mul_nonneg (g_pos H (a.degree - 1)).le hY)
  have h3 : ∑ j, nrm K l (B Q i j) ≤ C := (H.sum i).trans (by nlinarith [H.κ1 i])
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 / 4 * g C N (a.degree + 1) * Y / C by positivity)
  have h5 := mul_le_mul_of_nonneg_right (two_steps H a.degree) hY
  have h6 : C * (1 / 4 * g C N (a.degree + 1) * Y / C) = 1 / 4 * g C N (a.degree + 1) * Y := by field_simp
  rw [h6] at h4
  nlinarith

/-- The maximum principle. -/
theorem max_principle (a : V →₀ ℕ) : nrm K l (M Q a) ≤ g C N a.degree * nrm K l (M Q 0) := by
  set S : Finset (V →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := V) (2 * K)).toFinset with hS
  have memS : ∀ a, a ∈ S ↔ a.degree ≤ 2 * K := by intro a; simp [hS]
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun a => nrm K l (M Q a) / g C N a.degree) ⟨0, by rw [memS]; simp⟩
  set Y := nrm K l (M Q m) / g C N m.degree with hYd
  have hY : 0 ≤ Y := div_nonneg (nrm_nonneg H.l0 _) (g_pos H _).le
  have hM : ∀ a, nrm K l (M Q a) ≤ g C N a.degree * Y := by
    intro a
    rcases le_or_gt a.degree (2 * K) with h | h
    · have := hmax a ((memS a).2 h)
      rw [div_le_iff₀ (g_pos H _)] at this; linarith
    · rw [nrm_M_zero H a h]; exact mul_nonneg (g_pos H _).le hY
  have hF := nrm_nonneg (K := K) H.l0 (M Q 0)
  suffices h : Y ≤ nrm K l (M Q 0) from (hM a).trans (mul_le_mul_of_nonneg_left h (g_pos H _).le)
  by_cases h0 : m = 0
  · rw [hYd, h0]; simp [g]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hc; push Not at hc; exact h0 (by ext i; simp [hc])
    have e : m = (m - single i 1) + single i 1 := by
      ext t; by_cases ht : i = t
      · subst ht; simp; omega
      · simp [Finsupp.single_apply, ht]
    have hd : m.degree = (m - single i 1).degree + 1 := by
      conv_lhs => rw [e]
      rw [map_add]; simp
    have h1 := half H hY hM (m - single i 1) i
    rw [← e, ← hd] at h1
    have h2 : nrm K l (M Q m) = g C N m.degree * Y := by rw [hYd]; field_simp [(g_pos H m.degree).ne']
    have h3 := g_pos H m.degree
    have : Y ≤ 0 := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos h3 hc]
    linarith

/-- With the weight κ when all indices are equal. -/
theorem κ_M (i : V) (b : ℕ) : nrm K l (M Q (single i (b + 1))) ≤ g C N (b + 1) * (κ i * nrm K l (M Q 0)) := by
  have hC := H.C0
  have hF := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hM := max_principle H
  have hd : (single i b).degree = b := by simp
  have hN := H.N0
  have hκ := H.κ0 i
  have g0 := g_pos H (b + 1)
  rw [single_add]
  have h1 := rec_nrm H (single i b) i (u := g C N (b - 1) * nrm K l (M Q 0)) (w := 1 / 4 * g C N (b + 1) * nrm K l (M Q 0) / C)
    (fun j hj => by have := deg_sub H _ j hj; rw [hd] at this; rw [← this]; exact hM _)
    (fun j => by have := U_step' H hF hM (single i b) j; rw [hd] at this; rw [le_div_iff₀ hC, mul_comm]; exact this)
  have h2 : ∑ j, nrm K l (B Q i j) * (single i b) j ≤ κ i * (C / N * b) := by
    rw [sum_eq_single i (by intro j _ hj; simp [Finsupp.single_apply, hj.symm]) (by simp), Finsupp.single_eq_same]
    calc _ ≤ C * κ i / N * b := mul_le_mul_of_nonneg_right (H.dia i) (by positivity)
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (g_pos H (b - 1)).le hF)
  have h4 := mul_le_mul_of_nonneg_right (H.sum i) (show 0 ≤ 1 / 4 * g C N (b + 1) * nrm K l (M Q 0) / C by positivity)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (two_steps H b) hF) hκ
  have h6 : C * κ i * (1 / 4 * g C N (b + 1) * nrm K l (M Q 0) / C) = κ i * (1 / 4 * g C N (b + 1) * nrm K l (M Q 0)) := by
    field_simp
  rw [h6] at h4
  have h7 : 0 ≤ κ i * (g C N (b + 1) * nrm K l (M Q 0)) := by positivity
  nlinarith

theorem κ_U (i : V) (b : ℕ) : nrm K l (U Q (single i (b + 1)) i) ≤ 2 * g C N (b + 1) * (κ i * nrm K l (M Q 0)) := by
  have hF := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hd : (single i (b + 1)).degree = b + 1 := by simp
  have := U_chain H (mul_nonneg (H.κ0 i) hF) i (2 * K + 1) (single i (b + 1)) (by omega) (fun s => by
    rw [← single_add, hd, show b + 1 + s = (b + s) + 1 by ring]; exact κ_M H i (b + s))
  rwa [hd] at this

theorem max_U (a : V →₀ ℕ) (j : V) : nrm K l (U Q a j) ≤ 2 * g C N a.degree * nrm K l (M Q 0) :=
  U_step H (nrm_nonneg H.l0 _) (max_principle H) a j

/-! ## Fixed degrees -/

theorem g_two : g C N 2 ≤ 6 * C / N := by
  have h1 := H.C0; have h2 := H.N0
  rw [g, prod_range_succ, prod_range_succ, prod_range_zero, one_mul, x, x, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  push_cast; field_simp; norm_num

theorem g_four : g C N 4 ≤ 84 * C ^ 2 / N ^ 2 := by
  have h1 := H.C0; have h2 := H.N0
  have h3 : x C N 3 * x C N 4 ≤ 14 * C / N := by
    rw [x, x, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    push_cast; field_simp; norm_num
  have h4 := mul_le_mul (g_two H) h3 (mul_nonneg (x_pos H 2).le (x_pos H 3).le) (by positivity)
  rw [g_succ, g_succ, mul_assoc]
  refine h4.trans (le_of_eq ?_)
  field_simp; norm_num

theorem g_six : g C N 6 ≤ 1848 * C ^ 3 / N ^ 3 := by
  have h1 := H.C0; have h2 := H.N0
  have h3 : x C N 5 * x C N 6 ≤ 22 * C / N := by
    rw [x, x, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    push_cast; field_simp; norm_num
  have h4 := mul_le_mul (g_four H) h3 (mul_nonneg (x_pos H 4).le (x_pos H 5).le) (by positivity)
  rw [g_succ, g_succ, mul_assoc]
  refine h4.trans (le_of_eq ?_)
  field_simp; norm_num

end
end DiagonalExpansion
