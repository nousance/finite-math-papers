module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The effective-bias argument in Section 25 of Paper 2.
A block of c independent uniforms on [0,2] has mean square
1 + 1/(3c) after averaging. Independent blocks give an obstruction to
having a high moment arbitrarily close to 1 at bounded block size.
The input is stated for any law with the same first two moments.
-/

open Finset MeasureTheory ProbabilityTheory

namespace BlockMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The squared mean of a block, computed by separating diagonal pairs. -/
theorem mean_square {c : ℕ} (hc : 0 < c) (U : Fin c → Ω → ℝ)
    (hind : iIndepFun U μ) (hm : ∀ i, Measurable (U i))
    (hb : ∀ i ω, ‖U i ω‖ ≤ 2) (h1 : ∀ i, (∫ ω, U i ω ∂μ) = 1)
    (h2 : ∀ i, (∫ ω, (U i ω) ^ 2 ∂μ) = 4/3) :
    (∫ ω, ((∑ i, U i ω) / (c : ℝ)) ^ 2 ∂μ) = 1 + 1 / (3 * c) := by
  have hprod (i j) : Integrable (fun ω => U i ω * U j ω) μ := by
    refine Integrable.of_bound (by fun_prop) (2 * 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb i ω) (hb j ω) (norm_nonneg _) (by norm_num)
  have hpair (i j) : (∫ ω, U i ω * U j ω ∂μ) = 1 + if i = j then 1/3 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [← sq, h2, ite_true]
      norm_num
    rw [(hind.indepFun h).integral_fun_mul_eq_mul_integral
      (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable, h1, h1]
    simp [h]
  simp_rw [div_pow, sq (∑ i, U i _), Finset.sum_mul, Finset.mul_sum]
  rw [integral_div, integral_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hprod _ j), hpair, Finset.sum_add_distrib]
  simp
  have hc' : (c : ℝ) ≠ 0 := by positivity
  field_simp

/-- AM–GM in the integral-power form needed for an even moment. -/
theorem block_bound {l : ℕ} (hl : 0 < l) (x : Fin l → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, (x i) ^ 2) ≤ ((∑ i, x i) / l) ^ (2 * l) := by
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) x
    (by intros; norm_num) (by simpa using hl) (fun i _ => hx i)
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one,
    Real.rpow_one, one_mul] at h
  have hp : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h l
  rw [Real.rpow_inv_natCast_pow hp hl.ne'] at hpow
  rw [Finset.prod_pow, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ hp hpow 2

/-- Independent block means, with c letters in each block. The assumptions
specify independence within blocks and independence of the vectors of draws. -/
theorem high_moment {l c : ℕ} (hl : 0 < l) (hc : 0 < c) (U : Fin l → Ω → Fin c → ℝ)
    (hblocks : iIndepFun U μ)
    (hind : ∀ i, iIndepFun (fun j ω => U i ω j) μ)
    (hm : ∀ i j, Measurable (fun ω => U i ω j))
    (hn : ∀ i ω j, 0 ≤ U i ω j) (hb : ∀ i ω j, U i ω j ≤ 2)
    (h1 : ∀ i j, (∫ ω, U i ω j ∂μ) = 1)
    (h2 : ∀ i j, (∫ ω, (U i ω j) ^ 2 ∂μ) = 4/3) :
    (1 + 1/(3 * (c : ℝ))) ^ l ≤
      ∫ ω, ((∑ i, ∑ j, U i ω j) / (l * (c : ℝ))) ^ (2 * l) ∂μ := by
  let avg (v : Fin c → ℝ) := (∑ j, v j) / (c : ℝ)
  let B (i : Fin l) (ω : Ω) : ℝ := avg (U i ω)
  have mB (i) : Measurable (B i) := by unfold B avg; fun_prop
  have nB (i ω) : 0 ≤ B i ω := div_nonneg (sum_nonneg fun j _ => hn i ω j) (by positivity)
  have bB (i ω) : B i ω ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < c)).mpr
    exact (sum_le_sum (s := univ) fun j _ => hb i ω j).trans_eq (by simp [mul_comm])
  have sqB (i) : (∫ ω, (B i ω)^2 ∂μ) = 1 + 1/(3 * c) :=
    mean_square hc (fun j ω => U i ω j) (hind i) (hm i)
      (fun j ω => by rw [Real.norm_of_nonneg (hn i ω j)]; exact hb i ω j) (h1 i) (h2 i)
  have intB : Integrable (fun ω => ∏ i, (B i ω)^2) μ := by
    refine Integrable.of_bound (by fun_prop) ((2^2 : ℝ)^l) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (prod_nonneg fun _ _ => sq_nonneg _)]
    exact (Finset.prod_le_prod₀ (fun i _ => sq_nonneg (B i ω))
      (fun i _ => pow_le_pow_left₀ (nB i ω) (bB i ω) 2)).trans_eq (by simp)
  have intAvg : Integrable (fun ω => ((∑ i, B i ω) / l) ^ (2 * l)) μ := by
    refine Integrable.of_bound (by fun_prop) ((2 : ℝ)^(2*l)) (Filter.Eventually.of_forall fun ω => ?_)
    have p : 0 ≤ (∑ i, B i ω) / (l : ℝ) :=
      div_nonneg (sum_nonneg fun i _ => nB i ω) (by positivity)
    rw [Real.norm_of_nonneg (pow_nonneg p _)]
    apply pow_le_pow_left₀ p
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < l)).mpr
    exact (sum_le_sum (s := univ) fun i _ => bB i ω).trans_eq (by simp [mul_comm])
  have step := integral_mono intB intAvg (fun ω => block_bound hl (fun i => B i ω) (nB · ω))
  have split : iIndepFun B μ := hblocks.comp (fun _ => avg) (by unfold avg; intro i; fun_prop)
  rw [split.integral_fun_prod_comp (f := fun _ x => x ^ 2)
    (fun i => (mB i).aemeasurable) (by intro i; fun_prop)] at step
  simp_rw [sqB] at step
  simpa only [prod_const, card_univ, Fintype.card_fin, B, avg, ← sum_div, div_div,
    mul_comm] using step

/-- The Kth power of an average is at most the average Kth power after
one uniformly random deletion. This is pointwise, before any other draw. -/
theorem delete_one {n : ℕ} (hn : 0 < n) (K : ℕ) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    ((∑ i, x i) / (n + 1 : ℝ)) ^ K ≤
      (∑ i, ((∑ j ∈ univ.erase i, x j) / n) ^ K) / (n + 1 : ℝ) := by
  let g (i) := (∑ j ∈ univ.erase i, x j) / (n : ℝ)
  have h := (convexOn_pow (𝕜 := ℝ) K).map_sum_le
    (t := univ) (w := fun _ => (n + 1 : ℝ)⁻¹) (p := g)
    (fun _ _ => by positivity)
    (by simp [mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0)])
    (fun i _ => div_nonneg (sum_nonneg fun j _ => hx j) (by positivity))
  have hid : ∑ i, g i = ∑ i, x i := by
    simp only [g, sum_erase_eq_sub (mem_univ _), ← Finset.sum_div,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp
    ring
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [hid, inv_mul_eq_div, inv_mul_eq_div] at h
  exact h

omit [IsProbabilityMeasure μ] in
/-- A common upper bound on the moments after each deletion transfers to
the whole sample. For exchangeable draws the deleted moments coincide. -/
theorem deletion_bound {n : ℕ} (hn : 0 < n) (K : ℕ) (x : Fin (n+1) → Ω → ℝ)
    (hx : ∀ i ω, 0 ≤ x i ω) (M : ℝ)
    (hi : Integrable (fun ω => ((∑ i, x i ω) / (n + 1 : ℝ)) ^ K) μ)
    (hd : ∀ i, Integrable (fun ω => ((∑ j ∈ univ.erase i, x j ω) / n) ^ K) μ)
    (hb : ∀ i, (∫ ω, ((∑ j ∈ univ.erase i, x j ω) / n) ^ K ∂μ) ≤ M) :
    (∫ ω, ((∑ i, x i ω) / (n + 1 : ℝ)) ^ K ∂μ) ≤ M := by
  have hj := (integrable_finsetSum univ (fun i _ => hd i)).div_const (n + 1 : ℝ)
  refine (integral_mono hi hj (fun ω => delete_one hn K (x · ω) (hx · ω))).trans ?_
  rw [integral_div, integral_finsetSum _ (fun i _ => hd i)]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  exact (sum_le_sum (s := univ) (fun i _ => hb i)).trans_eq (by simp [mul_comm])

end BlockMoments
