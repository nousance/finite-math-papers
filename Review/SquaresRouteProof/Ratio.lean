module

public import Review.SquaresAtomsProof.Anti
public import Review.SquaresPatternsProof.Rows

@[expose] public section

/-! # From independent entries to regular tables -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood SquaresAt
open scoped Classical

/-- The weight of the arrays of columns with all line sums d in an event. -/
def pay {n : ℕ} (p : ℝ) (d : ℕ) (F : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  ∑ c : Fin n → Fin n → Bool, if (∀ k, #{i | c k i = true} = d) ∧ (∀ i, #{k | c k i = true} = d) ∧ F c then ∏ k, wt p (c k) else 0

lemma wt_weight {n : ℕ} (p : ℝ) {x : Fin n → Bool} {d : ℕ} (h : #{i | x i = true} = d) : wt p x = MarginLower.rowWeight p n d := by
  unfold wt MarginLower.rowWeight
  rw [prod_ite, prod_const, prod_const, h]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
  rw [card_univ, Fintype.card_fin] at this
  omega

lemma wt_sum {n : ℕ} (p : ℝ) : ∑ x : Fin n → Bool, wt p x = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun _ b => if b = true then p else 1 - p))
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at h
  unfold wt
  rw [← h]; simp

lemma reg_iff {n a : ℕ} (X : Table n n) : Reg a a X ↔ (∀ k, #{i | SquaresLn.tr X k i = true} = a) ∧ ∀ i, #{k | SquaresLn.tr X k i = true} = a := by
  unfold Reg
  simp only [MarginCost.Answer.ones]
  exact and_comm

theorem ratio {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    ∀ F : (Fin n → Fin n → Bool) → Prop, (#{X : Table n n | Reg a a X ∧ F (SquaresLn.tr X)} : ℝ) ≤
      (#{X : Table n n | Reg a a X} : ℝ) * (Real.exp (n * Real.log n + 2 * n) * pay p a F) := by
  obtain ⟨M₀, h⟩ := regular_lower hη one_pos
  refine ⟨max M₀ 1, fun n hn p p1 p2 a ha F => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have low := h n n (by omega) le_rfl p p1 p2 a a ha ha
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  have e : pay p a F = (#{X : Table n n | Reg a a X ∧ F (SquaresLn.tr X)} : ℝ) * ω ^ n := by
    unfold pay
    rw [← sum_filter]
    calc _ = ∑ c ∈ univ.filter (fun c : Fin n → Fin n → Bool => (∀ k, #{i | c k i = true} = a) ∧ (∀ i, #{k | c k i = true} = a) ∧ F c), ω ^ n := by
          refine sum_congr rfl fun c hc => ?_
          rw [prod_congr rfl fun k _ => wt_weight p ((mem_filter.1 hc).2.1 k), prod_const, card_univ, Fintype.card_fin, hω]
      _ = _ := by
          rw [sum_const, nsmul_eq_mul]
          congr 2
          refine card_bij (fun c _ i k => c k i) ?_ ?_ ?_
          · intro c hc
            obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hc
            exact mem_filter.2 ⟨mem_univ _, (reg_iff _).2 ⟨h1, h2⟩, h3⟩
          · intro c _ c' _ e; funext k i; exact congrFun (congrFun e i) k
          · intro X hX
            obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
            exact ⟨SquaresLn.tr X, mem_filter.2 ⟨mem_univ _, ((reg_iff X).1 h1).1, ((reg_iff X).1 h1).2, h2⟩, rfl⟩
  rw [e]
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = #{X : Table n n | Reg a a X ∧ F (SquaresLn.tr X)} := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY]
  rw [← hω] at low
  have nrm : 1 ≤ norma p n n * (2 * n : ℝ) ^ n := by
    have w : width p n ^ 2 ≤ 2 * n := by
      unfold width
      rw [Real.sq_sqrt (by have := Real.pi_pos; positivity)]
      have s : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have : 2 * Real.pi * (p * (1 - p)) ≤ 2 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
      gcongr
    have w0 : 0 < width p n := by unfold width; have := Real.pi_pos; positivity
    unfold norma
    rw [← mul_pow, ← mul_pow]
    apply one_le_pow₀
    rw [← mul_inv, inv_mul_eq_div, one_le_div (by positivity)]
    linarith
  have c : (2 * n : ℝ) ^ n * Real.exp (1 * n) ≤ Real.exp (n * Real.log n + 2 * n) := by
    have : (2 * n : ℝ) ^ n ≤ Real.exp (n * Real.log n + n) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 * n by positivity), ← Real.exp_natCast_mul, Real.log_mul (by norm_num) n0.ne']
      apply Real.exp_le_exp.2
      nlinarith [Real.log_two_lt_d9]
    calc _ ≤ Real.exp (n * Real.log n + n) * Real.exp (1 * n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = #{X : Table n n | Reg a a X} := ⟨_, rfl⟩
  rw [← hR] at low ⊢
  have R0 : 0 ≤ R := by rw [hR]; positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at low
  calc Y = Y * 1 := (mul_one _).symm
    _ ≤ Y * ((R * ω ^ n * Real.exp (1 * n)) * (2 * n : ℝ) ^ n) := by gcongr; exact nrm.trans (by gcongr)
    _ = R * (((2 * n : ℝ) ^ n * Real.exp (1 * n)) * (Y * ω ^ n)) := by ring
    _ ≤ _ := by gcongr

end SquaresRt
