module

public import Review.LostBudgetProof.Lists

@[expose] public section

/-!
# Types and reports of groups of several sizes, drawn together
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {I : Type*} [Fintype I]

/-- An estimator for groups indexed by any finite set bounds the least risk. -/
theorem any_le {h T : ℕ} (l : I → ℕ) (hl : ∀ i, 1 ≤ l i) (lT : ∑ i, l i ≤ T)
    (est : (∀ i, Quotient (reportSetoid G (l i))) → Measure (Types G))
    (pe : ∀ d, IsProbabilityMeasure (est d)) {B : ℝ≥0∞}
    (H : ∀ μ : Measure (Types G), IsProbabilityMeasure μ → LostPrinciple.atMost h μ →
      ∑ d : ∀ i, Quotient (reportSetoid G (l i)),
        ENNReal.ofReal (∏ i, ∫ t, chance G (d i).out t ∂μ) * wasserstein G (est d) μ ≤ B) :
    riskAny G h T ≤ B := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let P := Equiv.piCongrLeft (fun i => Quotient (reportSetoid G (l i))) e
  refine iInf_le_of_le (Fintype.card I) (iInf_le_of_le (fun j => l (e j)) (iInf_le_of_le
    ⟨fun j => hl _, by rw [Equiv.sum_comp e l]; exact lT⟩ ?_))
  refine iInf₂_le_of_le (fun d => est (P d)) (fun d => pe _) (iSup₂_le fun μ ⟨pμ, aμ⟩ => ?_)
  refine le_trans (le_of_eq ?_) (H μ pμ aμ)
  rw [← Equiv.sum_comp P]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 2
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : P d (e j) = d j := Equiv.piCongrLeft_apply_apply _ _ _ _
  rw [this]

/-- Types and reports of all groups. -/
abbrev Draw (S : Finset (Types G)) (l : I → ℕ) : Type _ :=
  ∀ i, {s // s ∈ S} × Quotient (reportSetoid G (l i))

/-- Expected value for types and reports of all groups drawn together. -/
def expect (μ : Measure (Types G)) (S : Finset (Types G)) (l : I → ℕ) (F : Draw S l → ℝ) : ℝ :=
  ∑ ω : Draw S l, (∏ i, joint μ S (l i) (ω i)) * F ω

variable {μ : Measure (Types G)} {S : Finset (Types G)} {l : I → ℕ}

theorem weight_nonneg (ω : Draw S l) : 0 ≤ ∏ i, joint μ S (l i) (ω i) :=
  Finset.prod_nonneg fun _ _ => joint_nonneg _ _ _ _

theorem expect_mono {F F' : Draw S l → ℝ} (h : ∀ ω, F ω ≤ F' ω) : expect μ S l F ≤ expect μ S l F' :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (weight_nonneg ω)

theorem expect_add (F F' : Draw S l → ℝ) :
    expect μ S l (fun ω => F ω + F' ω) = expect μ S l F + expect μ S l F' := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_mul (a : ℝ) (F : Draw S l → ℝ) :
    expect μ S l (fun ω => a * F ω) = a * expect μ S l F := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expect_sum {A : Type*} (s : Finset A) (F : A → Draw S l → ℝ) :
    expect μ S l (fun ω => ∑ a ∈ s, F a ω) = ∑ a ∈ s, expect μ S l (F a) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Independence. -/
theorem expect_prod (f : ∀ i, {s // s ∈ S} × Quotient (reportSetoid G (l i)) → ℝ) :
    expect μ S l (fun ω => ∏ i, f i (ω i)) = ∏ i, ∑ x, joint μ S (l i) x * f i x := by
  simp only [expect, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

variable [MeasurableSingletonClass (Types G)] [IsProbabilityMeasure μ]

theorem expect_const (hl : ∀ i, 1 ≤ l i) (hμ : ∀ᵐ x ∂μ, x ∈ S) (a : ℝ) :
    expect μ S l (fun _ => a) = a := by
  have := expect_prod (μ := μ) (S := S) (l := l) fun _ _ => 1
  simp only [mul_one, joint_total (hl _) hμ, Finset.prod_const_one] at this
  have e : (fun _ : Draw S l => a) = fun ω => a * 1 := by simp
  rw [e, expect_mul, this, mul_one]

/-- A function of one group. -/
theorem expect_one (hl : ∀ i, 1 ≤ l i) (hμ : ∀ᵐ x ∂μ, x ∈ S) (i : I)
    (f : {s // s ∈ S} × Quotient (reportSetoid G (l i)) → ℝ) :
    expect μ S l (fun ω => f (ω i)) = ∑ x, joint μ S (l i) x * f x := by
  let g : ∀ j, {s // s ∈ S} × Quotient (reportSetoid G (l j)) → ℝ :=
    Function.update (fun _ _ => 1) i f
  have e1 (ω : Draw S l) : ∏ j, g j (ω j) = f (ω i) := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hj; simp [g, hj]
    · simp
  have h := expect_prod (μ := μ) g
  simp only [e1] at h
  rw [h, Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj; simp [g, hj, joint_total (hl j) hμ]
  · simp

/-- An event that needs every group of a set A, times a function of one group outside of A. -/
theorem expect_none (hl : ∀ i, 1 ≤ l i) (hμ : ∀ᵐ x ∂μ, x ∈ S) (A : Finset I) (y : {s // s ∈ S}) {i : I}
    (hi : i ∉ A) (f : {s // s ∈ S} × Quotient (reportSetoid G (l i)) → ℝ) :
    expect μ S l (fun ω => (∏ j ∈ A, (1 - mark y (ω j))) * f (ω i)) =
      (1 - μ.real {y.1})^A.card * ∑ x, joint μ S (l i) x * f x := by
  let g : ∀ j, {s // s ∈ S} × Quotient (reportSetoid G (l j)) → ℝ :=
    Function.update (fun j x => if j ∈ A then 1 - mark y x else 1) i f
  have split (F : I → ℝ) (hF : ∀ j, j ∉ A → j ≠ i → F j = 1) : ∏ j, F j = (∏ j ∈ A, F j) * F i := by
    rw [mul_comm, ← Finset.prod_insert hi]
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    rw [Finset.mem_insert, not_or] at hj
    exact hF j hj.2 hj.1
  have ne {j} (hj : j ∈ A) : j ≠ i := fun e => hi (e ▸ hj)
  have e1 (ω : Draw S l) : ∏ j, g j (ω j) = (∏ j ∈ A, (1 - mark y (ω j))) * f (ω i) := by
    rw [split _ fun j h1 h2 => by simp [g, h1, h2]]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by simp [g, hj, ne hj]
    · simp [g]
  have h := expect_prod (μ := μ) g
  simp only [e1] at h
  rw [h, split _ fun j h1 h2 => by simp [g, h1, h2, joint_total (hl j) hμ]]
  congr 1
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [g, Function.update_of_ne (ne hj), hj, ite_true, mul_sub, mul_one, Finset.sum_sub_distrib,
      joint_total (hl j) hμ, joint_first (hl j)]
  · simp [g]

/-- Pointwise bounds for the error bound the risk. -/
theorem expect_error (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (est : (∀ i, Quotient (reportSetoid G (l i))) → Measure (Types G)) {Ψ : Draw S l → ℝ}
    (Ψ0 : ∀ ω, 0 ≤ Ψ ω)
    (h : ∀ ω : Draw S l, wasserstein G (est fun i => (ω i).2) μ ≤ ENNReal.ofReal (Ψ ω)) :
    ∑ d : ∀ i, Quotient (reportSetoid G (l i)),
      ENNReal.ofReal (∏ i, ∫ t, chance G (d i).out t ∂μ) * wasserstein G (est d) μ ≤
        ENNReal.ofReal (expect μ S l Ψ) := by
  have e (d : ∀ i, Quotient (reportSetoid G (l i))) :
      ENNReal.ofReal (∏ i, ∫ t, chance G (d i).out t ∂μ) =
        ∑ ω : Draw S l with (fun i => (ω i).2) = d, ENNReal.ofReal (∏ i, joint μ S (l i) (ω i)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => weight_nonneg ω]
    congr 1
    have a (i) : ∫ t, chance G (d i).out t ∂μ = ∑ x with x.2 = d i, joint μ S (l i) x :=
      (joint_second hμ (d i)).symm
    simp only [a]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp [Fintype.mem_piFinset, funext_iff]
  simp only [e, Finset.sum_mul]
  calc _ = ∑ d : ∀ i, Quotient (reportSetoid G (l i)), ∑ ω : Draw S l with (fun i => (ω i).2) = d,
        ENNReal.ofReal (∏ i, joint μ S (l i) (ω i)) * wasserstein G (est fun i => (ω i).2) μ :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ω hω => by
          rw [(Finset.mem_filter.mp hω).2]
    _ = ∑ ω : Draw S l, ENNReal.ofReal (∏ i, joint μ S (l i) (ω i)) *
          wasserstein G (est fun i => (ω i).2) μ :=
        Finset.sum_fiberwise (s := univ) (g := fun (ω : Draw S l) i => (ω i).2) _
    _ ≤ ∑ ω : Draw S l, ENNReal.ofReal ((∏ i, joint μ S (l i) (ω i)) * Ψ ω) :=
        Finset.sum_le_sum fun ω _ => by
          rw [ENNReal.ofReal_mul (weight_nonneg ω)]
          exact mul_le_mul_right (h ω) _
    _ = _ := (ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (weight_nonneg ω) (Ψ0 ω)).symm

end LostBudget
