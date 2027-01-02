module

public import Review.DiagonalRowsProof.Density
public import Review.MarginGoodProof.Layout

@[expose] public section

/-! # Second and fourth moments of a linear form in a uniform row of given weight -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

variable {n a : ℕ} {p : ℝ}

lemma sq_word (ha : (a : ℝ) = p * n) {x : Fin n → Bool} (hx : x ∈ words n a) : ∑ j, bit p (x j) ^ 2 = n * (p * (1 - p)) := by
  rw [← lap_self ha hx]; unfold lap; exact sum_congr rfl fun j _ => sq _

lemma cov_values (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) (i j : Fin n) :
    cov n a p i j = n.choose a * (if i = j then p * (1 - p) else -(p * (1 - p)) / (n - 1)) := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have dg : ∀ i, cov n a p i i = n.choose a * (p * (1 - p)) := by
    intro i
    have h1 : ∑ k, cov n a p k k = n.choose a * (n * (p * (1 - p))) := by
      unfold cov
      rw [sum_comm, sum_congr rfl fun x hx => (sum_congr rfl fun j _ => (sq _).symm).trans (sq_word ha hx), sum_const, card_words, nsmul_eq_mul]
    rw [sum_congr rfl fun k _ => cov_diag p k i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have : (n : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ this; rw [h1]; ring
  split_ifs with e
  · subst e; exact dg _
  · have h1 : ∑ k, cov n a p i k = 0 := by
      unfold cov
      rw [sum_comm]
      refine sum_eq_zero fun x hx => ?_
      rw [← mul_sum, bit_sum ha hx, mul_zero]
    rw [← add_sum_erase univ _ (mem_univ i), dg, sum_congr rfl fun k hk => cov_off p (ne_of_mem_erase hk).symm e, sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)] at h1
    push_cast at h1
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    linarith

/-- The second moment of a linear form: sampling without replacement. -/
theorem second_eq (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) (w : Fin n → ℝ) :
    ∑ x ∈ words n a, (∑ j, w j * bit p (x j)) ^ 2 =
      n.choose a * (p * (1 - p) * n / (n - 1) * (∑ j, w j ^ 2 - (∑ j, w j) ^ 2 / n)) := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : ∑ x ∈ words n a, (∑ j, w j * bit p (x j)) ^ 2 = ∑ i, ∑ j, w i * w j * cov n a p i j := by
    have : ∀ x : Fin n → Bool, (∑ j, w j * bit p (x j)) ^ 2 = ∑ i, ∑ j, w i * w j * (bit p (x i) * bit p (x j)) := by
      intro x; rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    unfold cov
    simp only [this, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have e2 : ∀ i j, w i * w j * cov n a p i j = n.choose a * (p * (1 - p)) *
      ((if i = j then w i * w j * (1 + 1 / ((n : ℝ) - 1)) else 0) - w i * w j / ((n : ℝ) - 1)) := by
    intro i j
    rw [cov_values hn ha]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    split_ifs <;> field_simp <;> ring
  rw [e1]
  simp only [e2, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  rw [← sum_mul]
  have e3 : ∑ i, ∑ j, w i * w j / ((n : ℝ) - 1) = (∑ j, w j) ^ 2 / (n - 1) := by
    rw [sq, sum_mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by rw [sum_div]
  rw [e3]
  have e4 : ∑ i, w i * w i = ∑ j, w j ^ 2 := sum_congr rfl fun _ _ => (sq _).symm
  rw [e4]
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma exp_quad {x : ℝ} (h : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le h
  linarith [(abs_le.1 this).2]

/-- The exponential moment, from Maclaurin's inequality. -/
lemma exp_moment (hn : 0 < n) (h : a ≤ n) (ha : (a : ℝ) = p * n) (θ : Fin n → ℝ) (θ0 : ∑ j, θ j = 0) (θ1 : ∀ j, |θ j| ≤ 1) :
    ∑ x ∈ words n a, Real.exp (∑ j, θ j * bit p (x j)) ≤ n.choose a * Real.exp (∑ j, θ j ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mac := MarginGood.maclaurin hn h (fun j => Real.exp (θ j)) fun _ => Real.exp_pos _
  have e : ∑ x ∈ words n a, Real.exp (∑ j, θ j * bit p (x j)) =
      ∑ x : Fin n → Bool, (if ∑ i, (x i).toNat = a then ∏ i, (if x i then Real.exp (θ i) else 1) else 0) := by
    rw [← sum_filter]
    refine sum_congr (by ext x; simp [words, MarginPairs.ones]) fun x _ => ?_
    rw [Real.exp_sum] <;> skip
    have : ∀ j, θ j * bit p (x j) = (if x j then θ j else 0) - p * θ j := by
      intro j; unfold bit; cases x j <;> simp <;> ring
    rw [← Real.exp_sum]
    simp only [this]
    rw [sum_sub_distrib, ← mul_sum, θ0, mul_zero, sub_zero, Real.exp_sum]
    exact prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [e]
  refine mac.trans ?_
  gcongr
  have m1 : (∑ i, Real.exp (θ i)) / n ≤ Real.exp ((∑ j, θ j ^ 2) / n) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ n0, add_mul, div_mul_cancel₀ _ n0.ne']
    refine (sum_le_sum fun j _ => exp_quad (θ1 j)).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, θ0]; simp; ring
  calc _ ≤ Real.exp ((∑ j, θ j ^ 2) / n) ^ a := by gcongr
    _ = Real.exp (a * ((∑ j, θ j ^ 2) / n)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        have : (a : ℝ) ≤ n := by exact_mod_cast h
        have s0 : 0 ≤ ∑ j, θ j ^ 2 := by positivity
        calc _ = (a / n) * ∑ j, θ j ^ 2 := by ring
          _ ≤ 1 * ∑ j, θ j ^ 2 := by gcongr; exact (div_le_one n0).2 this
          _ = _ := one_mul _

/-- The fourth moment of a linear form with coefficients of size at most one. -/
theorem fourth_le (hn : 0 < n) (h : a ≤ n) (ha : (a : ℝ) = p * n) (w : Fin n → ℝ) (w1 : ∀ j, |w j| ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hw : ∑ j, w j ^ 2 ≤ B) : ∑ x ∈ words n a, (∑ j, w j * bit p (x j)) ^ 4 ≤ 2304 * B ^ 2 * n.choose a := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (∑ j, w j) / n := ⟨_, rfl⟩
  have μ1 : |μ| ≤ 1 := by
    rw [hμ, abs_div, abs_of_pos n0, div_le_one n0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ => w1 j).trans (by simp))
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt B := ⟨_, rfl⟩
  have r1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hB
  have r2 : r ^ 2 = B := by rw [hr]; exact Real.sq_sqrt (by linarith)
  let θ : Fin n → ℝ := fun j => (w j - μ) / (2 * r)
  have θ0 : ∑ j, θ j = 0 := by
    simp only [θ]; rw [← sum_div, sum_sub_distrib, hμ]; simp; left; field_simp; ring
  have θ1 : ∀ j, |θ j| ≤ 1 := by
    intro j
    simp only [θ]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_one (by positivity)]
    calc _ ≤ |w j| + |μ| := abs_sub _ _
      _ ≤ 2 * r := by linarith [w1 j]
  have θ2 : ∑ j, θ j ^ 2 ≤ 1 / 4 := by
    simp only [θ, div_pow]
    rw [← sum_div, div_le_iff₀ (by positivity)]
    have : ∑ j, (w j - μ) ^ 2 = ∑ j, w j ^ 2 - n * μ ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib]
      rw [← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ∑ j, w j = n * μ := by rw [hμ]; field_simp
      rw [this]; ring
    rw [this, mul_pow, r2]
    nlinarith [mul_nonneg n0.le (sq_nonneg μ)]
  have lin : ∀ x ∈ words n a, ∑ j, w j * bit p (x j) = 2 * r * ∑ j, θ j * bit p (x j) := by
    intro x hx
    have : ∑ j, θ j * bit p (x j) = (∑ j, w j * bit p (x j) - μ * ∑ j, bit p (x j)) / (2 * r) := by
      rw [mul_sum, ← sum_sub_distrib, sum_div]; exact sum_congr rfl fun j _ => by simp only [θ]; ring
    rw [this, bit_sum ha hx]; field_simp; ring
  have four : ∀ y : ℝ, y ^ 4 ≤ 24 * (Real.exp y + Real.exp (-y)) := by
    intro y
    have h1 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 4
    have h2 : |y| ^ 4 = y ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h2] at h1
    have h3 : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
      rcases abs_cases y with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith [Real.exp_pos y, Real.exp_pos (-y)]
    norm_num [Nat.factorial] at h1
    linarith
  have ex : Real.exp (∑ j, θ j ^ 2) ≤ 3 := (Real.exp_le_exp.2 (θ2.trans (by norm_num))).trans Real.exp_one_lt_three.le
  have M1 := exp_moment hn h ha θ θ0 θ1
  have M2 := exp_moment hn h ha (fun j => -θ j) (by rw [sum_neg_distrib, θ0, neg_zero]) (fun j => by rw [abs_neg]; exact θ1 j)
  simp only [neg_mul, sum_neg_distrib, neg_sq] at M2
  calc _ = ∑ x ∈ words n a, (2 * r) ^ 4 * (∑ j, θ j * bit p (x j)) ^ 4 := sum_congr rfl fun x hx => by rw [lin x hx, mul_pow]
    _ ≤ ∑ x ∈ words n a, (2 * r) ^ 4 * (24 * (Real.exp (∑ j, θ j * bit p (x j)) + Real.exp (-∑ j, θ j * bit p (x j)))) := by
        gcongr with x _; exact four _
    _ = (2 * r) ^ 4 * (24 * (∑ x ∈ words n a, Real.exp (∑ j, θ j * bit p (x j)) + ∑ x ∈ words n a, Real.exp (-∑ j, θ j * bit p (x j)))) := by
        rw [← mul_sum, ← mul_sum, sum_add_distrib]
    _ ≤ (2 * r) ^ 4 * (24 * (n.choose a * 3 + n.choose a * 3)) := by
        gcongr
        · exact M1.trans (by gcongr)
        · exact M2.trans (by gcongr)
    _ = _ := by rw [← r2]; ring

end DiagonalRows
