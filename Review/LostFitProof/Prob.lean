module

public import Review.LostFitProof.Good

@[expose] public section

/-!
# Types and reports of N groups drawn together
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample LostTypes LostRisk LostStable LostMove

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- Whether the first part is s. -/
def mark {A B : Type*} (s : A) (x : A × B) : ℝ := if x.1 = s then 1 else 0

theorem mark_box {A B : Type*} (s : A) (x y : A × B) : mark s x - mark s y ≤ 1 := by
  unfold mark
  split_ifs <;> norm_num

/-- Probability of a type and a report of one group. -/
def joint (μ : Measure (Types G)) (T : Finset (Types G)) (n : ℕ)
    (x : {s // s ∈ T} × Quotient (reportSetoid G n)) : ℝ :=
  μ.real {x.1.1} * chance G x.2.out x.1.1

theorem joint_nonneg (μ : Measure (Types G)) (T : Finset (Types G)) (n : ℕ) (x) : 0 ≤ joint μ T n x :=
  mul_nonneg measureReal_nonneg (chance_nonneg _ _)

variable [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)} [IsProbabilityMeasure μ]
  {T : Finset (Types G)} {n : ℕ}

omit [MeasurableSingletonClass (Types G)] [IsProbabilityMeasure μ] in
theorem joint_sum (F : {s // s ∈ T} × Quotient (reportSetoid G n) → ℝ) :
    ∑ x, joint μ T n x * F x = ∑ s : {s // s ∈ T}, μ.real {s.1} * ∑ r, chance G r.out s.1 * F (s, r) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by simp only [joint]; ring

theorem weights_total (hμ : ∀ᵐ x ∂μ, x ∈ T) : ∑ s : {s // s ∈ T}, μ.real {s.1} = 1 := by
  rw [Finset.sum_coe_sort T fun s => μ.real {s}]
  have := LostPrinciple.integral_atoms hμ 1
  simpa using this.symm

theorem joint_le (hμ : ∀ᵐ x ∂μ, x ∈ T) {F : {s // s ∈ T} × Quotient (reportSetoid G n) → ℝ} {B : ℝ}
    (h : ∀ s, ∑ r, chance G r.out s.1 * F (s, r) ≤ B) : ∑ x, joint μ T n x * F x ≤ B := by
  rw [joint_sum]
  refine (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) measureReal_nonneg).trans ?_
  rw [← Finset.sum_mul, weights_total hμ, one_mul]

theorem joint_total (hn : 1 ≤ n) (hμ : ∀ᵐ x ∂μ, x ∈ T) : ∑ x, joint μ T n x = 1 := by
  have := joint_sum (μ := μ) (T := T) (n := n) fun _ => 1
  simp only [mul_one, chance_total hn] at this
  rw [this, weights_total hμ]

omit [MeasurableSingletonClass (Types G)] [IsProbabilityMeasure μ] in
theorem joint_first (hn : 1 ≤ n) (s : {s // s ∈ T}) :
    ∑ x, joint μ T n x * mark s x = μ.real {s.1} := by
  rw [joint_sum, Finset.sum_eq_single s]
  · simp [mark, chance_total hn]
  · intro t _ h
    simp [mark, h]
  · simp

theorem joint_second (hμ : ∀ᵐ x ∂μ, x ∈ T) (r : Quotient (reportSetoid G n)) :
    ∑ x with x.2 = r, joint μ T n x = law μ n r := by
  have := joint_sum (μ := μ) (T := T) (n := n) fun x => if x.2 = r then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [Finset.sum_filter, this, law_atoms hμ, ← Finset.sum_coe_sort T fun s => μ.real {s} * chance G r.out s]

/-- The types of the groups. -/
def types {N : ℕ} (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) (i : Fin N) : Types G :=
  (x i).1.1
/-- The reports of the groups. -/
def given {N : ℕ} (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) (i : Fin N) :
    Quotient (reportSetoid G n) := (x i).2

/-- Expected values of functions of the reports. -/
theorem mean_given (hμ : ∀ᵐ x ∂μ, x ∈ T) {N : ℕ} (F : (Fin N → Quotient (reportSetoid G n)) → ℝ) :
    ∑ x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n), draws (joint μ T n) x * F (given x) =
      ∑ d, (∏ i, law μ n (d i)) * F d := by
  refine (draws_map (joint μ T n) Prod.snd F).trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => Eq.trans ?_ (joint_second hμ (d i))
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

omit [IsProbabilityMeasure μ] in
theorem weight_error (hn : 1 ≤ n) {N : ℕ} (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n))
    (s : {s // s ∈ T}) : (equal (types x)).real {s.1} - μ.real {s.1} =
      error (joint μ T n) (mark s) x := by
  rw [equal_real, error, joint_first hn, frequency]
  have e : ((univ.filter fun i => types x i = s.1).card : ℝ) = ∑ i, mark s (x i) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (x i).1 = s
    · simp [mark, types, h]
    · have : ¬ (x i).1.1 = s.1 := fun k => h (Subtype.ext k)
      simp [mark, types, h, this]
  rw [e]

/-- Mean error of the weights. -/
theorem weights_mean (hn : 1 ≤ n) (hμ : ∀ᵐ x ∂μ, x ∈ T) {N : ℕ} (hN : 1 ≤ N) :
    ∑ x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n), draws (joint μ T n) x *
      (∑ s ∈ T, |(equal (types x)).real {s} - μ.real {s}|) ≤ T.card * (1/√N) := by
  have e (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) :
      ∑ s ∈ T, |(equal (types x)).real {s} - μ.real {s}| =
        ∑ s : {s // s ∈ T}, |error (joint μ T n) (mark s) x| := by
    rw [← Finset.sum_coe_sort T fun s => |(equal (types x)).real {s} - μ.real {s}|]
    exact Finset.sum_congr rfl fun s _ => by rw [weight_error hn]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun s _ => first_moment (joint_nonneg μ T n) (joint_total hn hμ)
    (mark_box s) hN).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

theorem weights_tail (hn : 1 ≤ n) (hμ : ∀ᵐ x ∂μ, x ∈ T) {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    ∑ x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n), draws (joint μ T n) x *
      (∑ s ∈ T, if a < |(equal (types x)).real {s} - μ.real {s}| then 1 else 0) ≤
        T.card * (2 * Real.exp (-2*N*a^2)) := by
  have e (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) :
      (∑ s ∈ T, if a < |(equal (types x)).real {s} - μ.real {s}| then (1:ℝ) else 0) =
        ∑ s : {s // s ∈ T},
          if a < |error (joint μ T n) (mark s) x| then 1 else 0 := by
    rw [← Finset.sum_coe_sort T fun s =>
      if a < |(equal (types x)).real {s} - μ.real {s}| then (1:ℝ) else 0]
    exact Finset.sum_congr rfl fun s _ => by rw [weight_error hn]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  have g (s : {s // s ∈ T}) := deviation (joint_nonneg μ T n) (joint_total hn hμ)
    (mark_box s) hN ha
  simp only [Finset.sum_filter] at g
  simp only [mul_ite, mul_one, mul_zero]
  refine (Finset.sum_le_sum fun s _ => g s).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Observed proportions far from the type. -/
theorem places_far (hn : 1 ≤ n) (hμ : ∀ᵐ x ∂μ, x ∈ T) {N : ℕ} (i : Fin N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n), draws (joint μ T n) x *
      (if ρ < typeDist G (seen G hn (given x i)) (types x i) then 1 else 0) ≤
        Fintype.card ι * (2 * Real.exp (-2*n*ρ^2)) := by
  refine (draws_one (joint_total hn hμ) i fun y => if ρ < typeDist G (seen G hn y.2) y.1.1
    then (1:ℝ) else 0).trans_le ?_
  exact joint_le hμ fun s => seen_far hn s.1 hρ

theorem places_square (hn : 1 ≤ n) (hμ : ∀ᵐ x ∂μ, x ∈ T) {N : ℕ} (i : Fin N) :
    ∑ x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n), draws (joint μ T n) x *
      typeDist G (seen G hn (given x i)) (types x i) ^ 2 ≤ Fintype.card ι * (1/n) := by
  refine (draws_one (joint_total hn hμ) i fun y => typeDist G (seen G hn y.2) y.1.1 ^ 2).trans_le ?_
  exact joint_le hμ fun s => seen_square hn s.1

omit [MeasurableSingletonClass (Types G)] in
/-- A bound for the Wasserstein distance from the largest distance of two atoms. -/
theorem wasserstein_atoms {ν : Measure (Types G)} [IsProbabilityMeasure ν] {S : Finset (Types G)}
    (hμ : ∀ᵐ x ∂μ, x ∈ T) (hν : ∀ᵐ x ∂ν, x ∈ S) {M : ℝ} (h : ∀ a ∈ S, ∀ b ∈ T, typeDist G a b ≤ M) :
    wasserstein G ν μ ≤ ENNReal.ofReal M := by
  refine iInf₂_le_of_le (ν.prod μ) ⟨by simp, by simp⟩ ?_
  have a1 : ∀ᵐ z ∂ν.prod μ, z.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae hν
  have a2 : ∀ᵐ z ∂ν.prod μ, z.2 ∈ T := Measure.quasiMeasurePreserving_snd.ae hμ
  calc _ ≤ ∫⁻ _, ENNReal.ofReal M ∂ν.prod μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [a1, a2] with z h1 h2
        exact ENNReal.ofReal_le_ofReal (h _ h1 _ h2)
    _ = _ := by simp

end LostFit
