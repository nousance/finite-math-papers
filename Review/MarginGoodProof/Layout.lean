module

public import Review.MarginCostProof.Exact
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Uniform blocks of rows

A uniform block of given size meets a given set of rows in at least a quarter of
the expected number, except with exponentially small probability. The proof uses
Maclaurin's inequality, which is contained in the log-concavity of Newton. -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

/-- Maclaurin's inequality for positive numbers, with subsets written as binary words. -/
theorem maclaurin {N h : ℕ} (hN : 0 < N) (hh : h ≤ N) (v : Fin N → ℝ) (hv : ∀ i, 0 < v i) :
    ∑ x : Fin N → Bool, (if ∑ i, (x i).toNat = h then ∏ i, (if x i then v i else 1) else 0) ≤
      N.choose h * ((∑ i, v i) / N) ^ h := by
  obtain ⟨c, hc⟩ := normal_gen (u := fun _ : Fin N => (1 : ℝ)) (v := v) (fun _ => one_pos) hv
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have c0 : c 0 = 1 := by
    have h := hc.coeff 0
    rw [gen_coeff] at h
    rw [sum_eq_single (fun _ => false)] at h
    · simpa using h.symm
    · intro x _ hx
      rw [ite_eq_right]
      intro h0
      apply hx; funext i
      have := (sum_eq_zero_iff.1 h0) i (mem_univ i)
      cases hxi : x i <;> simp [hxi] at this ⊢
    · simp
  have c1 : N * c 1 = ∑ i, v i := by
    have h := hc.coeff 1
    rw [Nat.choose_one_right] at h
    rw [← h]
    -- the linear coefficient of a product
    have lin : ∀ (m : ℕ) (w : Fin m → ℝ),
        (gen (fun _ => 1) w).coeff 0 = 1 ∧ (gen (fun _ => 1) w).coeff 1 = ∑ i, w i := by
      intro m
      induction m with
      | zero => intro w; simp [gen, Polynomial.coeff_one]
      | succ m ih =>
        intro w
        have e : gen (fun _ => 1) w = (Polynomial.C 1 + Polynomial.C (w 0) * Polynomial.X) *
            gen (fun _ => 1) (fun j => w j.succ) := by simp [gen, Fin.prod_univ_succ]
        obtain ⟨i0, i1⟩ := ih (fun j => w j.succ)
        rw [e, add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        refine ⟨by simp [i0], ?_⟩
        have x1 : ((Polynomial.X : Polynomial ℝ) * gen (fun _ => (1 : ℝ)) (fun j => w j.succ)).coeff 1 = 1 := by
          exact (Polynomial.coeff_X_mul _ 0).trans i0
        rw [x1, i1, Fin.sum_univ_succ]
        ring
    exact (lin N v).2
  have T := hc.tangent hN hh
  rw [pow_zero, mul_one, zero_add, c0, div_one, one_mul] at T
  rw [← gen_coeff (fun _ => 1) v h, hc.coeff]
  have : c 1 = (∑ i, v i) / N := by rw [← c1]; field_simp
  rw [← this]
  gcongr

/-- The tail for a uniform block. -/
theorem layout_tail {N h : ℕ} (hN : 0 < N) (hh : h ≤ N) (F : Finset (Fin N)) :
    (#{x : Fin N → Bool | ∑ i, (x i).toNat = h ∧
        (#{i ∈ F | x i = true} : ℝ) ≤ (h * #F / N : ℝ) / 4} : ℝ) ≤
      N.choose h * Real.exp (-((h * #F / N : ℝ) / 4)) := by
  set μ : ℝ := h * #F / N with hμ
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have μ0 : 0 ≤ μ := by positivity
  set v : Fin N → ℝ := fun i => if i ∈ F then Real.exp (-1) else 1 with hv
  have vp : ∀ i, 0 < v i := by intro i; simp only [hv]; split_ifs <;> positivity
  have E1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ); norm_num at this ⊢; linarith
  have val : ∀ x : Fin N → Bool, ∏ i, (if x i then v i else 1) =
      Real.exp (-(#{i ∈ F | x i = true} : ℝ)) := by
    intro x
    have : ∏ i, (if x i then v i else 1) = ∏ i ∈ F, (if x i then Real.exp (-1) else 1) := by
      rw [← prod_filter_mul_prod_filter_not univ (· ∈ F)]
      have a1 : ∏ i ∈ univ.filter (fun i => i ∉ F), (if x i then v i else 1) = 1 := by
        apply prod_eq_one
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        simp [hv, hi]
      rw [a1, mul_one]
      have : univ.filter (· ∈ F) = F := by ext; simp
      rw [this]
      apply prod_congr rfl
      intro i hi; simp [hv, hi]
    rw [this, ← prod_filter, prod_const, ← Real.exp_natCast_mul]
    congr 1; ring
  have S : (∑ i, v i) / N ≤ Real.exp (-(#F / N / 2 : ℝ)) := by
    have s1 : ∑ i, v i ≤ N - #F / 2 := by
      have : ∀ i, v i ≤ 1 - (if i ∈ F then 1 / 2 else 0) := by
        intro i; simp only [hv]; split_ifs <;> linarith
      calc _ ≤ ∑ i : Fin N, (1 - (if i ∈ F then (1 : ℝ) / 2 else 0)) := sum_le_sum fun i _ => this i
        _ = _ := by rw [sum_sub_distrib]; simp; ring
    calc _ ≤ (N - #F / 2 : ℝ) / N := by gcongr
      _ = -(#F / N / 2 : ℝ) + 1 := by field_simp; ring
      _ ≤ _ := Real.add_one_le_exp _
  have mac := maclaurin hN hh v vp
  simp only [val] at mac
  have low : (#{x : Fin N → Bool | ∑ i, (x i).toNat = h ∧
      (#{i ∈ F | x i = true} : ℝ) ≤ μ / 4} : ℝ) * Real.exp (-(μ / 4)) ≤
      ∑ x : Fin N → Bool, (if ∑ i, (x i).toNat = h then
        Real.exp (-(#{i ∈ F | x i = true} : ℝ)) else 0) := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_le_sum
    intro x _
    by_cases h1 : ∑ i, (x i).toNat = h
    · by_cases h2 : (#{i ∈ F | x i = true} : ℝ) ≤ μ / 4
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]
        exact Real.exp_le_exp.2 (neg_le_neg h2)
      · rw [ite_eq_right fun h => h2 h.2, ite_eq_left h1]; positivity
    · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1]
  have up : ((∑ i, v i) / N) ^ h ≤ Real.exp (-(μ / 2)) := by
    calc _ ≤ Real.exp (-(#F / N / 2 : ℝ)) ^ h :=
          pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => (vp i).le) n0.le) S h
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; rw [hμ]; ring
  have total := low.trans (mac.trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _)))
  have e : (N.choose h : ℝ) * Real.exp (-(μ / 2)) =
      (N.choose h * Real.exp (-(μ / 4))) * Real.exp (-(μ / 4)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e] at total
  exact le_of_mul_le_mul_right total (Real.exp_pos _)

end MarginGood
