module

public import Review.DiagonalSecondProof.Frame

@[expose] public section

/-! # The remainders of the resolvent series

B = zS - z^2 S^2 + ... - (-z)^p S^p + Rem_p, with Σ_j |Rem_p(i,j)|^2 ≤ c s^(2p+2). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- The terms of degree > p of B. -/
def Rem (x : Ctx) (p : ℕ) (i j : x.V) : PowerSeries ℝ := PowerSeries.mk fun l => if l ≤ p then 0 else -((-x.S) ^ l) i j

/-- c z^k. -/
def mo (c : ℝ) (k : ℕ) : PowerSeries ℝ := PowerSeries.monomial k c

theorem coeff_mo (c : ℝ) (k l : ℕ) : PowerSeries.coeff l (mo c k) = if l = k then c else 0 := by rw [mo, PowerSeries.coeff_monomial]

theorem N_mo (x : Ctx) (c : ℝ) (k : ℕ) : x.N (mo c k) ≤ |c| * 4 ^ k := by
  have h : ∀ l ∈ range (x.K + 1), |PowerSeries.coeff l (mo c k)| * (4 : ℝ) ^ l = if l = k then |c| * 4 ^ k else 0 := by
    intro l _; rw [coeff_mo]; split_ifs with h
    · rw [h]
    · simp
  rw [Ctx.N, nrm, sum_congr rfl h, sum_ite_eq']
  split_ifs
  · exact le_rfl
  · positivity

theorem mo_mul (a b : ℝ) (k l : ℕ) : mo a k * mo b l = mo (a * b) (k + l) := by
  rw [mo, mo, mo, PowerSeries.monomial_mul_monomial]

theorem mo_smul (a b : ℝ) (k : ℕ) : a • mo b k = mo (a * b) k := by rw [mo, mo, ← map_smul]; rfl

theorem mo_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) (k : ℕ) : ∑ i ∈ t, mo (f i) k = mo (∑ i ∈ t, f i) k := by
  simp only [mo, map_sum]

theorem mo_add (a b : ℝ) (k : ℕ) : mo a k + mo b k = mo (a + b) k := by simp only [mo, map_add]
theorem mo_neg (a : ℝ) (k : ℕ) : -mo a k = mo (-a) k := by simp only [mo, map_neg]
theorem mo_zero (k : ℕ) : mo 0 k = 0 := by simp only [mo, map_zero]

theorem npow (i j : x.V) (k : ℕ) : ((-x.S) ^ k) i j = (-1) ^ k * (x.S ^ k) i j := by
  rw [neg_pow]
  rcases neg_one_pow_eq_or ℝ k with h | h
  · have : (-1 : Matrix x.V x.V ℝ) ^ k = 1 := by
      rcases Nat.even_or_odd k with e | o
      · exact e.neg_one_pow
      · rw [o.neg_one_pow] at h; norm_num at h
    rw [h, this, one_mul, one_mul]
  · have : (-1 : Matrix x.V x.V ℝ) ^ k = -1 := by
      rcases Nat.even_or_odd k with e | o
      · rw [e.neg_one_pow] at h; norm_num at h
      · exact o.neg_one_pow
    rw [h, this, neg_one_mul, neg_one_mul, Matrix.neg_apply]

theorem Rem_succ (p : ℕ) (i j : x.V) : Rem x p i j = mo ((-1) ^ p * (x.S ^ (p + 1)) i j) (p + 1) + Rem x (p + 1) i j := by
  ext l
  rw [map_add, coeff_mo, Rem, Rem, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h1 : l = p + 1
  · subst h1; simp only [if_true, le_refl, if_neg (show ¬(p + 1 ≤ p) by omega), npow]; ring
  · rw [if_neg h1]
    by_cases h2 : l ≤ p
    · rw [if_pos h2, if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega)]; simp

theorem B_Rem (i j : x.V) : x.B i j = Rem x 0 i j := by
  ext l
  rw [Ctx.B, DiagonalExpansion.B, Rem, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h : l = 0 <;> simp [h]

/-- Rows of powers of S. -/
theorem pow_row (h : Ok A x) (t : ℕ) (i : x.V) : ∑ j, (x.S ^ (t + 1)) i j ^ 2 ≤ ((A * x.s) ^ 2) ^ (t + 1) := by
  have h1 := pow_op h.good t fun d => blk x.T d i
  have h2 := col_sq h.good i
  have hw := wt1 h.good i
  have hw0 := wt0 h.good i
  have sy : ∀ (k : ℕ) (a b : x.V), (x.S ^ k) a b = (x.S ^ k) b a := by
    intro k a b
    have : (x.S ^ k).transpose = x.S ^ k := by rw [Matrix.transpose_pow, Ctx.S, symT]
    exact congrFun (congrFun this b) a
  have e : ∀ j, (x.S ^ (t + 1)) i j = ∑ b, (blk x.T ^ t) j b * blk x.T b i := fun j => by
    rw [sy, pow_succ, Matrix.mul_apply]; rfl
  simp only [e]
  refine h1.trans ?_
  have h3 : ∑ a, blk x.T a i ^ 2 ≤ (A * x.s) ^ 2 := by
    refine h2.trans ?_
    rw [div_eq_mul_one_div, h.inv, mul_pow]
    have : 0 ≤ A ^ 2 * x.s ^ 2 := by positivity
    nlinarith
  calc _ ≤ ((A * x.s) ^ t) ^ 2 * (A * x.s) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem Rem_row (A : ℝ) (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i : x.V, ∑ j, x.N (Rem x p i j) ^ 2 ≤ c * x.s ^ (2 * p + 2) := by
  refine ⟨4 * (64 * A ^ 2) ^ (p + 1), by positivity, fun x h i => ?_⟩
  have hs := h.s0; have hA := h.A1
  set y := 64 * (A * x.s) ^ 2 with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1 / 4 := by
    have : 0 ≤ A * x.s := by positivity
    have := h.small; rw [hy]; nlinarith
  have h1 : ∀ j, x.N (Rem x p i j) ^ 2 ≤ 2 * ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), 64 ^ t * (x.S ^ t) i j ^ 2 := by
    intro j
    have e : x.N (Rem x p i j) = ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), (1 / 2 : ℝ) ^ t * (8 ^ t * |(x.S ^ t) i j|) := by
      rw [Ctx.N, nrm, range_eq_Ico]
      have hz : ∀ t ∈ Ico 0 (max (p + 1) (x.K + 1)), t ∉ Ico 0 (x.K + 1) ∪ Ico (p + 1) (max (p + 1) (x.K + 1)) → True := fun _ _ _ => trivial
      have h0 : ∀ t : ℕ, ¬ p + 1 ≤ t → |PowerSeries.coeff t (Rem x p i j)| * (4 : ℝ) ^ t = 0 := by
        intro t ht; rw [Rem, PowerSeries.coeff_mk, if_pos (by omega)]; simp
      rw [← sum_filter_add_sum_filter_not (Ico 0 (x.K + 1)) (fun t => p + 1 ≤ t),
        sum_eq_zero (s := (Ico 0 (x.K + 1)).filter fun t => ¬ p + 1 ≤ t) (fun t ht => h0 t (mem_filter.1 ht).2), add_zero]
      refine sum_congr ?_ ?_
      · ext t; simp only [mem_filter, mem_Ico]; omega
      · intro t ht
        rw [Rem, PowerSeries.coeff_mk, if_neg (by have := (mem_Ico.1 ht).1; omega), abs_neg, npow, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, ← mul_assoc, ← mul_pow, mul_comm]
        norm_num
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h2 : ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), ((1 / 2 : ℝ) ^ t) ^ 2 ≤ 2 := by
      have g1 : ∀ N : ℕ, ∑ t ∈ range N, (1 / 2 : ℝ) ^ t ≤ 2 := fun N => by
        have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
        rw [this]
        have : 0 < (1 / 2 : ℝ) ^ N := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
      refine le_trans (le_trans (sum_le_sum fun t _ => ?_) (sum_le_sum_of_subset_of_nonneg (t := range (max (p + 1) (x.K + 1)))
        (fun t ht => by rw [mem_range]; exact (mem_Ico.1 ht).2) fun _ _ _ => by positivity)) (g1 _)
      have a1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a0 : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
      nlinarith
    have h3 : ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), ((8 : ℝ) ^ t * |(x.S ^ t) i j|) ^ 2 ≤
        ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), 64 ^ t * (x.S ^ t) i j ^ 2 := le_of_eq (sum_congr rfl fun t _ => by
          rw [mul_pow, sq_abs, ← pow_mul, mul_comm t 2, pow_mul]; norm_num)
    exact (mul_le_mul h2 h3 (by positivity) (by norm_num))
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← mul_sum, sum_comm]
  have h4 : ∀ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), ∑ j, 64 ^ t * (x.S ^ t) i j ^ 2 ≤ y ^ (p + 1) * (1 / 4) ^ (t - (p + 1)) := by
    intro t ht
    have ht1 := (mem_Ico.1 ht).1
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [← mul_sum]
    have := pow_row h u i
    calc _ ≤ 64 ^ (u + 1) * ((A * x.s) ^ 2) ^ (u + 1) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = y ^ (u + 1) := by rw [hy, mul_pow 64]
      _ = y ^ (p + 1) * y ^ (u + 1 - (p + 1)) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h4) (by norm_num)).trans ?_
  rw [← mul_sum, sum_Ico_eq_sum_range]
  have g1 : ∀ N : ℕ, ∑ t ∈ range N, (1 / 4 : ℝ) ^ t ≤ 2 := fun N => by
    have := geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) N
    rw [this]
    have : 0 < (1 / 4 : ℝ) ^ N := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have g2 : ∑ t ∈ range (max (p + 1) (x.K + 1) - (p + 1)), (1 / 4 : ℝ) ^ (p + 1 + t - (p + 1)) ≤ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (g1 _)
    congr 1; omega
  calc _ ≤ 2 * (y ^ (p + 1) * 2) := by gcongr
    _ = _ := by rw [hy, show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul, mul_pow A, ← mul_assoc 64, mul_pow (64 * A ^ 2)]; ring

/-- Entries of the remainder. -/
theorem Rem_ent (A : ℝ) (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i j : x.V, x.N (Rem x p i j) ≤ c * x.s ^ (p + 1) := by
  obtain ⟨c, c0, hc⟩ := Rem_row A p
  refine ⟨√c, by positivity, fun x h i j => ?_⟩
  have hs := h.s0
  have h1 := (single_le_sum (f := fun j => x.N (Rem x p i j) ^ 2) (fun _ _ => by positivity) (mem_univ j)).trans (hc x h i)
  refine (abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => (le_abs_self _).trans h)
  rw [mul_pow, Real.sq_sqrt c0, ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring]; exact h1

theorem S_ent (h : Ok A x) (i j : x.V) : |x.S i j| ≤ A * x.s ^ 2 := by
  have hA := h.A1
  have h0 : 0 ≤ A * x.s ^ 2 := by positivity
  have h1 : ∀ i j, |x.T i j| ≤ A * x.s ^ 2 := fun i j => by
    have := h.good.ent i j; rwa [div_eq_mul_one_div, h.inv] at this
  rcases i with i | i <;> rcases j with j | j <;> simp [Ctx.S, blk, h1, h0]

theorem S_row (h : Ok A x) (i : x.V) : ∑ j, x.S i j ^ 2 ≤ (A * x.s) ^ 2 := by
  have := pow_row h 0 i; simpa using this

theorem S_sym (i j : x.V) : x.S i j = x.S j i := blk_symm x.T i j

/-- ℓ1 from ℓ2, twice. -/
theorem l1_of_l2 (h : Ok A x) (f : x.V → x.V → ℝ) {c : ℝ} (c0 : 0 ≤ c) {k : ℕ} (hf : ∀ i, ∑ j, f i j ^ 2 ≤ c * x.s ^ (2 * k + 2)) :
    ∀ i, (∑ j, |f i j|) ≤ √(2 * c) * x.s ^ k := by
  intro i
  have hs := h.s0
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun j => |f i j|) fun _ => 1
  simp only [mul_one, sq_abs, one_pow, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at h1
  refine (abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => (le_abs_self _).trans h)
  refine h1.trans ?_
  push_cast
  calc _ ≤ c * x.s ^ (2 * k + 2) * (x.n + x.n) := mul_le_mul_of_nonneg_right (hf i) (by positivity)
    _ = 2 * c * x.s ^ (2 * k) * (x.n * x.s ^ 2) := by ring
    _ = _ := by rw [h.ns, mul_one, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2]

theorem card_V (h : Ok A x) (c : ℝ) : ∑ _i : x.V, c = 2 * x.n * c := by
  rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Σ_j |Rem_p(i,j)| ≤ c s^p. -/
theorem Rem_l1 (A : ℝ) (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i : x.V, ∑ j, x.N (Rem x p i j) ≤ c * x.s ^ p := by
  obtain ⟨c, c0, hc⟩ := Rem_row A p
  refine ⟨√(2 * c), by positivity, fun x h i => ?_⟩
  have := l1_of_l2 h (fun i j => x.N (Rem x p i j)) c0 (fun i => hc x h i) i
  simpa only [abs_of_nonneg (N0 x _)] using this

theorem Rem_sym (h : Ok A x) (p : ℕ) (i j : x.V) : Rem x p i j = Rem x p j i := by
  ext l
  have : ∀ k : ℕ, ((-x.S) ^ k) i j = ((-x.S) ^ k) j i := by
    intro k
    rw [npow, npow]
    have : (x.S ^ k).transpose = x.S ^ k := by rw [Matrix.transpose_pow, Ctx.S, symT]
    rw [← congrFun (congrFun this i) j]; rfl
  rw [Rem, Rem, PowerSeries.coeff_mk, PowerSeries.coeff_mk, this]

end DiagonalSecond
