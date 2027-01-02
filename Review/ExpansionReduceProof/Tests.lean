module

public import Review.ExpansionReduceProof.Tail
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-! # Few failures in many independent tests -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix MeasureTheory ProbabilityTheory ExpansionTermsReduction
open scoped Classical ENNReal

variable {m n d N : ℕ} {ρ δ : ℝ}

/-- The sum of the first binomial coefficients, by comparison with a binomial law of parameter `t`. -/
theorem choose_sum {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) (n : ℕ) :
    ∑ l ∈ range (⌊t * n⌋₊ + 1), (n.choose l : ℝ) ≤ Real.exp (n * entropy t) := by
  have h1t : 0 < 1 - t := by linarith
  have hfl : (⌊t * n⌋₊ : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  have hLn : ⌊t * (n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n)
    (by linarith))
  have hterm (l : ℕ) (hl : l ∈ range (⌊t * n⌋₊ + 1)) :
      Real.exp (-(n * entropy t)) ≤ t ^ l * (1 - t) ^ (n - l) := by
    have hl' : l ≤ ⌊t * n⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h2 : (l : ℝ) ≤ t * n := le_trans (by exact_mod_cast hl') hfl
    have h3 : t ^ l * (1 - t) ^ (n - l) = Real.exp (l * Real.log t + (n - l) * Real.log (1 - t)) := by
      rw [Real.exp_add, ← Nat.cast_sub (hl'.trans hLn), Real.exp_natCast_mul, Real.exp_natCast_mul,
        Real.exp_log ht, Real.exp_log h1t]
    rw [h3]
    refine Real.exp_le_exp.mpr ?_
    have h4 : Real.log t ≤ Real.log (1 - t) := Real.log_le_log ht (by linarith)
    have h5 : 0 ≤ (t * n - l) * (Real.log (1 - t) - Real.log t) :=
      mul_nonneg (by linarith) (by linarith)
    rw [entropy]
    nlinarith
  have hsum : ∑ l ∈ range (⌊t * n⌋₊ + 1), (n.choose l : ℝ) * (t ^ l * (1 - t) ^ (n - l)) ≤ 1 := by
    have h2 := add_pow t (1 - t) n
    rw [add_sub_cancel, one_pow] at h2
    refine (sum_le_sum_of_subset_of_nonneg (t := range (n + 1))
      (range_subset_range.mpr (by omega)) fun l _ _ => by positivity).trans_eq ?_
    exact (sum_congr rfl fun l _ => mul_comm _ _).trans h2.symm
  have h6 : (∑ l ∈ range (⌊t * n⌋₊ + 1), (n.choose l : ℝ)) * Real.exp (-(n * entropy t)) ≤ 1 := by
    rw [sum_mul]
    exact (sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left (hterm l hl) (Nat.cast_nonneg _)).trans hsum
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h6
  exact h6

/-- The union bound over the sets of failures. -/
theorem failures_union {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Fin N → Set Ω} (hi : iIndepSet A P) {p : ℝ} (hp : 0 ≤ p) (hAp : ∀ i, P.real (A i) ≤ p) (L : ℕ) :
    P.real {ω | (univ.filter fun i => ω ∉ A i).card ≤ L} ≤
      ∑ l ∈ range (L + 1), (N.choose l : ℝ) * p ^ (N - l) := by
  have h1 : {ω | (univ.filter fun i => ω ∉ A i).card ≤ L} ⊆
      ⋃ F ∈ univ.filter (fun F : Finset (Fin N) => F.card ≤ L), ⋂ i ∈ Fᶜ, A i := by
    intro ω hω
    refine Set.mem_iUnion₂.mpr ⟨univ.filter fun i => ω ∉ A i, mem_filter.mpr ⟨mem_univ _, hω⟩, ?_⟩
    refine Set.mem_iInter₂.mpr fun i hi => ?_
    by_contra hn
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, hn⟩)
  refine (measureReal_mono h1 (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h2 (F : Finset (Fin N)) : P.real (⋂ i ∈ Fᶜ, A i) ≤ p ^ (N - F.card) := by
    rw [measureReal_def, hi.meas_biInter, ENNReal.toReal_prod]
    refine (prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg) fun i _ => hAp i).trans_eq ?_
    rw [prod_const, card_compl, Fintype.card_fin]
  refine (sum_le_sum fun F _ => h2 F).trans ?_
  have h3 := sum_powerset_apply_card (fun l => if l ≤ L then p ^ (N - l) else 0) (x := (univ : Finset (Fin N)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h3
  rw [sum_filter, h3]
  simp only [nsmul_eq_mul, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => by positivity
  exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hl).2)

theorem failures_sum {p t : ℝ} (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1/2) (hN : N ≤ n) :
    ∑ l ∈ range (⌊t * n⌋₊ + 1), (N.choose l : ℝ) * p ^ (N - l) ≤
      Real.exp (n * entropy t) * p ^ ((N : ℝ) - t * n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (choose_sum ht ht' n) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun l hl => ?_
  by_cases hlN : l ≤ N
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hlN)]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have h1 : (l : ℝ) ≤ t * n :=
    le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)) (Nat.floor_le (by positivity))
  refine mul_le_mul (by exact_mod_cast Nat.choose_le_choose l hN) ?_ (by positivity) (by positivity)
  rw [← Real.rpow_natCast, Nat.cast_sub hlN]
  exact Real.rpow_le_rpow_of_exponent_ge hp hp'.le (by linarith)

/-- The columns of a random matrix as independent tests. -/
theorem column_tests (h : IsLaw ρ δ) (P : (Fin m → Fin 3) → Prop) {p t : ℝ} (hp : 0 < p)
    (hp' : p < 1) (hP : wm ρ δ P ≤ p) (ht : 0 < t) (ht' : t < 1/2) (hN : N ≤ n) :
    pr ρ δ {x : Draw m N | ((univ.filter fun j => ¬ P fun i => x i j).card : ℝ) ≤ t * n} ≤
      Real.exp (n * entropy t) * p ^ ((N : ℝ) - t * n) := by
  have := entryLaw_prob h
  have : IsProbabilityMeasure (rowLaw ρ δ m) := by unfold rowLaw; infer_instance
  let Q : Measure (Fin N → Fin m → Fin 3) := Measure.pi fun _ => rowLaw ρ δ m
  have hQ : IsProbabilityMeasure Q := by simp only [Q]; infer_instance
  let A : Fin N → Set (Fin N → Fin m → Fin 3) := fun j => {y | P (y j)}
  have hA (j) : Q.real (A j) = wm ρ δ P := by
    rw [← rowLaw_event h P]
    have h1 : MeasurePreserving (Function.eval j) Q (rowLaw ρ δ m) :=
      measurePreserving_eval (fun _ : Fin N => rowLaw ρ δ m) j
    exact h1.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet
  have hi : iIndepSet A Q := by
    have h1 : iIndepFun (fun (j : Fin N) (y : Fin N → Fin m → Fin 3) => y j) Q :=
      iIndepFun_pi (μ := fun _ : Fin N => rowLaw ρ δ m) (X := fun _ => id) fun _ => aemeasurable_id
    refine (iIndepSet_iff_meas_biInter fun j => (Set.toFinite _).measurableSet).mpr fun S => ?_
    exact h1.measure_inter_preimage_eq_mul S (sets := fun _ => {y | P y})
      fun j _ => (Set.toFinite _).measurableSet
  have h2 : pr ρ δ {x : Draw m N | ((univ.filter fun j => ¬ P fun i => x i j).card : ℝ) ≤ t * n} =
      Q.real {y | (univ.filter fun j => y ∉ A j).card ≤ ⌊t * n⌋₊} := by
    have h3 := sum_measureReal_singleton (μ := Q)
      (univ.filter fun y : Fin N → Fin m → Fin 3 => (univ.filter fun j => y ∉ A j).card ≤ ⌊t * n⌋₊)
    rw [show ((univ.filter fun y : Fin N → Fin m → Fin 3 => (univ.filter fun j => y ∉ A j).card ≤
      ⌊t * n⌋₊ : Finset _) : Set (Fin N → Fin m → Fin 3)) =
        {y | (univ.filter fun j => y ∉ A j).card ≤ ⌊t * n⌋₊} by ext; simp] at h3
    rw [← h3, sum_filter]
    let e : Draw m N ≃ (Fin N → Fin m → Fin 3) :=
      ⟨fun x j i => x i j, fun y i j => y j i, fun _ => rfl, fun _ => rfl⟩
    refine Fintype.sum_equiv e _ _ fun x => ite_iff ?_ fun _ => ?_
    · exact (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ t * n)).symm
    · rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Finset.prod_comm]
      exact Finset.prod_congr rfl fun j _ => (rowLaw_real h _).symm
  rw [h2]
  exact (failures_union Q hi hp.le (fun j => (hA j).trans_le hP) _).trans (failures_sum hp hp' ht ht' hN)

/-- The factor `exp(H(t)) p^(1-t)` tends to `p` as `t` decreases to zero. -/
theorem entropy_choice {p c : ℝ} (hp : 0 < p) (hpc : p < c) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ Real.exp (entropy t) * p ^ (1 - t) < c := by
  have h1 : ContinuousAt (fun t : ℝ => Real.exp (entropy t) * p ^ (1 - t)) (0 : ℝ) := by
    have h2 : Continuous entropy := by
      have h3 : entropy = fun u => -(u * Real.log u) - (1 - u) * Real.log (1 - u) := by
        funext u
        rw [entropy]
        ring
      rw [h3]
      exact Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp (by fun_prop : Continuous fun u : ℝ => 1 - u))
    refine (Real.continuous_exp.comp h2).continuousAt.mul ?_
    exact (Real.continuousAt_const_rpow hp.ne').comp (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t) (0 : ℝ))
  have h2 : Real.exp (entropy 0) * p ^ (1 - (0 : ℝ)) < c := by simpa [entropy] using hpc
  obtain ⟨w, hw, h3⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds h2))
  refine ⟨min (w / 2) (1/4), by positivity, by linarith [min_le_right (w / 2) (1/4 : ℝ)], h3 ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith [min_le_left (w / 2) (1/4 : ℝ)]

end FiniteMath.Verification.ExpansionReduceSteps
end
