module

public import Review.LostBudgetProof.Groups
public import Review.LostBudgetProof.Flat

@[expose] public section

/-!
# Estimates for one group and for the mean of single trials
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

theorem eighth : Real.exp (1/8) ≤ 8/7 := by
  have c := Real.exp_bound_div_one_sub_of_interval (x := 1/8) (by norm_num) (by norm_num)
  norm_num at c ⊢
  exact c

/-- Exponential moment of the distance between a type and the observed proportions. -/
theorem seen_exp {n : ℕ} (hn : 1 ≤ n) (t : Types G) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out t * Real.exp (√n * typeDist G (seen G hn r) t) ≤
      Fintype.card ι * 3 := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  have P0 := p.2.1
  have P1 := p.2.2
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have ne : Nonempty ι := by
    by_contra k
    rw [not_nonempty_iff] at k
    have := P1
    simp at this
  rw [chance_sum hn p fun s => Real.exp (√n * typeDist G s (typeOf G p))]
  calc _ ≤ ∑ y : Fin n → ι, draws p.1 y * ∑ i,
        (Real.exp (√n * error p.1 (fun j => if j = i then 1 else 0) y) +
          Real.exp (-√n * error p.1 (fun j => if j = i then 1 else 0) y)) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (draws_nonneg P0 y)
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := ι))
          fun i => |error p.1 (fun j => if j = i then 1 else 0) y|
        have d : typeDist G (typeOf G (share hn y)) (typeOf G p) ≤
            |error p.1 (fun j => if j = i then 1 else 0) y| := by
          refine (typeDist_le _ _).trans ((dist_pi_le_iff (abs_nonneg _)).mpr fun k => ?_)
          rw [Real.dist_eq, share_error, ← hi]
          exact Finset.le_sup' (fun i => |error p.1 (fun j => if j = i then 1 else 0) y|) (Finset.mem_univ k)
        have s0 := Real.sqrt_nonneg (n:ℝ)
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left d s0)).trans ?_
        refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
          Real.exp (√n * error p.1 (fun j => if j = i then 1 else 0) y) +
          Real.exp (-√n * error p.1 (fun j => if j = i then 1 else 0) y))
          (fun _ _ => by positivity) (Finset.mem_univ i))
        rcases abs_cases (error p.1 (fun j => if j = i then 1 else 0) y) with ⟨e, _⟩ | ⟨e, _⟩
        · rw [e]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [e, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = ∑ i, (∑ y : Fin n → ι, draws p.1 y * Real.exp (√n * error p.1 (fun j => if j = i then 1 else 0) y) +
          ∑ y : Fin n → ι, draws p.1 y * Real.exp (-√n * error p.1 (fun j => if j = i then 1 else 0) y)) := by
        simp only [Finset.mul_sum, mul_add]
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
    _ ≤ ∑ _i : ι, (3:ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a := mean_exp P0 P1 (box i) hn (√n)
        have b := mean_exp P0 P1 (box i) hn (-√n)
        rw [neg_sq] at b
        rw [Real.sq_sqrt n0.le, show (n:ℝ)/(8*n) = 1/8 by field_simp] at a b
        have := eighth
        linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Mean distance. -/
theorem seen_mean {n : ℕ} (hn : 1 ≤ n) (t : Types G) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out t * typeDist G (seen G hn r) t ≤
      (Fintype.card ι + 1) * (1/√n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have r0 : (0:ℝ) < √n := Real.sqrt_pos.mpr n0
  have rr : √(n:ℝ)*√n = n := Real.mul_self_sqrt n0.le
  have pt (y : ℝ) : y ≤ √n * y^2 + 1/√n := by
    have h := sq_nonneg (√n * y - 1/2)
    have e : √(n:ℝ) * y^2 + 1/√n - y = ((√n * y - 1/2)^2 + 3/4) / √n := by field_simp; ring
    have := div_nonneg (add_nonneg h (by norm_num : (0:ℝ) ≤ 3/4)) r0.le
    linarith
  have sq := mul_le_mul_of_nonneg_left (seen_square hn t) r0.le
  calc _ ≤ ∑ r : Quotient (reportSetoid G n), chance G r.out t *
        (√n * typeDist G (seen G hn r) t^2 + 1/√n) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (pt _) (chance_nonneg _ _)
    _ = √n * ∑ r : Quotient (reportSetoid G n), chance G r.out t * typeDist G (seen G hn r) t^2 +
          (∑ r : Quotient (reportSetoid G n), chance G r.out t) * (1/√n) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ √n * (Fintype.card ι * (1/n)) + 1 * (1/√n) := by
        rw [chance_total hn]; linarith
    _ = _ := by
        have : √(n:ℝ) * (1/n) = 1/√n := by
          rw [mul_one_div, div_eq_div_iff n0.ne' r0.ne', one_mul, rr]
        rw [mul_left_comm, this]; ring

/-- The observed proportions have the right mean, when all labels are kept. -/
theorem seen_unbiased (hG : G = ⊥) {n : ℕ} (hn : 1 ≤ n) (t : Types G) (i : ι) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out t * (vec G (seen G hn r)).1 i = (vec G t).1 i := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  rw [chance_sum hn p fun s => (vec G s).1 i, vec_eq hG]
  have e (y : Fin n → ι) : draws p.1 y * (vec G (typeOf G (share hn y))).1 i =
      draws p.1 y * error p.1 (fun j => if j = i then 1 else 0) y + draws p.1 y * p.1 i := by
    rw [vec_eq hG, ← share_error hn]; ring
  simp only [e]
  rw [Finset.sum_add_distrib, error_mean p.2.2 _ hn, zero_add, ← Finset.sum_mul, draws_total p.2.2, one_mul]

variable {I : Type*} [Fintype I] {μ : Measure (Types G)} {S : Finset (Types G)} {l : I → ℕ}
  [MeasurableSingletonClass (Types G)] [IsProbabilityMeasure μ]

/-- Mean of centred bounded independent terms over a set A of groups. -/
theorem block_mean (hl : ∀ i, 1 ≤ l i) (hμ : ∀ᵐ x ∂μ, x ∈ S) {A : Finset I} (hA : A.Nonempty)
    (g : ∀ i, {s // s ∈ S} × Quotient (reportSetoid G (l i)) → ℝ) (hg : ∀ i x y, g i x - g i y ≤ 1) :
    expect μ S l (fun ω => |∑ i ∈ A, (g i (ω i) - ∑ x, joint μ S (l i) x * g i x)|) ≤ 2*√A.card := by
  have K0 : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have r0 : (0:ℝ) < √A.card := Real.sqrt_pos.mpr K0
  set r := √(A.card:ℝ) with hr
  have rr : r^2 = A.card := Real.sq_sqrt K0.le
  let m (i : I) : ℝ := ∑ x, joint μ S (l i) x * g i x
  let X (ω : Draw S l) : ℝ := ∑ i ∈ A, (g i (ω i) - m i)
  have ex (s : ℝ) (hs : s^2 = 1/A.card) : expect μ S l (fun ω => Real.exp (s * X ω)) ≤ 8/7 := by
    have e : (fun ω : Draw S l => Real.exp (s * X ω)) =
        fun ω => ∏ i, (if i ∈ A then Real.exp (s * (g i (ω i) - m i)) else 1) := by
      funext ω
      simp only [X]
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_ite_mem, Finset.univ_inter]
    rw [e, expect_prod fun i x => if i ∈ A then Real.exp (s * (g i x - m i)) else 1]
    calc _ ≤ ∏ i, (if i ∈ A then Real.exp (s^2*1^2/8) else 1) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (joint_nonneg _ _ _ _) (by split_ifs <;> positivity)) fun i _ => ?_
          by_cases h : i ∈ A
          · simp only [h, ite_true]
            exact hoeffding (joint_nonneg μ S (l i)) (joint_total (hl i) hμ) (g i) (hg i) s
          · simp [h, joint_total (hl i) hμ]
      _ = Real.exp (1/8) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Real.exp_natCast_mul, hs]
          congr 1; field_simp
      _ ≤ _ := eighth
  have a := ex (1/r) (by rw [div_pow, rr, one_pow])
  have b := ex (-(1/r)) (by rw [neg_sq, div_pow, rr, one_pow])
  have pt (ω : Draw S l) : |X ω| ≤ r * (Real.exp (1/r * X ω) + Real.exp (-(1/r) * X ω) + -1) := by
    have q := sq_le_exp (1/r * X ω)
    rw [← neg_mul] at q
    have y := sq_nonneg (|1/r * X ω| - 1)
    have sa := sq_abs (1/r * X ω)
    have e : |X ω| = r * |1/r * X ω| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/r)]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ r0.le
    nlinarith
  refine (expect_mono pt).trans ?_
  rw [expect_mul, expect_add, expect_add, expect_const hl hμ]
  have : r * (expect μ S l (fun ω => Real.exp (1/r * X ω)) +
      expect μ S l (fun ω => Real.exp (-(1/r) * X ω)) + -1) ≤ r * (8/7+8/7+-1) :=
    mul_le_mul_of_nonneg_left (by linarith) r0.le
  linarith

end LostBudget
