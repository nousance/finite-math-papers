module

public import Review.Tikhomirov.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Finite laws: basic calculus

Elementary facts about `ind`, `prob`, `expect`, `IsLaw` and the product weight
`piW` of `Defs.lean`: monotonicity, the union bound, complements, the product
formula `E ∏ f_i(ω_i) = ∏ E f_i` for independent coordinates
(`sum_piW_mul_prod`), marginals of a product law (`prob_piW_coord`) and the
one-coordinate Fubini identity (`sum_piW_update`). The Bernoulli weights are
laws for `0 ≤ p ≤ 1`.
-/

namespace Tikhomirov

open Finset

noncomputable section

/-! ## Indicators -/

theorem ind_of {P : Prop} (h : P) : ind P = 1 := by
  simp [ind, h]

theorem ind_of_not {P : Prop} (h : ¬P) : ind P = 0 := by
  simp [ind, h]

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P
  · rw [ind_of h]; exact zero_le_one
  · rw [ind_of_not h]

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P
  · rw [ind_of h]
  · rw [ind_of_not h]; exact zero_le_one

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_of hP, ind_of (h hP)]
  · rw [ind_of_not hP]; exact ind_nonneg Q

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [propext h]

/-- `1_P ≤ c` as soon as `c ≥ 0` and `c ≥ 1` on `P`. -/
theorem ind_le_of_imp {P : Prop} {c : ℝ} (hc : 0 ≤ c) (h : P → 1 ≤ c) : ind P ≤ c := by
  by_cases hP : P
  · rw [ind_of hP]; exact h hP
  · rw [ind_of_not hP]; exact hc

theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  by_cases hP : P
  · rw [ind_of hP, ind_of (Or.inl hP)]
    linarith [ind_nonneg Q]
  · by_cases hQ : Q
    · rw [ind_of hQ, ind_of (Or.inr hQ)]
      linarith [ind_nonneg P]
    · rw [ind_of_not (not_or.mpr ⟨hP, hQ⟩)]
      linarith [ind_nonneg P, ind_nonneg Q]

theorem ind_not (P : Prop) : ind (¬P) = 1 - ind P := by
  by_cases hP : P
  · rw [ind_of hP, ind_of_not (not_not.mpr hP)]; ring
  · rw [ind_of_not hP, ind_of hP]; ring

/-! ## Probabilities under a weight -/

section Prob

variable {Ω : Type*} [Fintype Ω]

theorem prob_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) : 0 ≤ prob μ E :=
  sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg _)

theorem prob_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob μ E ≤ prob μ F :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ind_mono (h ω)) (hμ ω)

theorem prob_congr (μ : Ω → ℝ) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob μ E = prob μ F :=
  sum_congr rfl fun ω _ => by rw [ind_congr (h ω)]

/-- Markov's inequality in its pointwise form: if `1_E ≤ f` then `P(E) ≤ E f`. -/
theorem prob_le_expect {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E : Ω → Prop} {f : Ω → ℝ}
    (h : ∀ ω, ind (E ω) ≤ f ω) : prob μ E ≤ expect μ f :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hμ ω)

theorem prob_true (μ : Ω → ℝ) : prob μ (fun _ => True) = ∑ ω, μ ω := by
  simp [prob, ind_of]

theorem prob_le_sum {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) : prob μ E ≤ ∑ ω, μ ω := by
  rw [← prob_true]
  exact prob_mono hμ fun _ _ => trivial

theorem IsLaw.prob_nonneg {μ : Ω → ℝ} (h : IsLaw μ) (E : Ω → Prop) : 0 ≤ prob μ E :=
  Tikhomirov.prob_nonneg h.nonneg E

theorem IsLaw.prob_le_one {μ : Ω → ℝ} (h : IsLaw μ) (E : Ω → Prop) : prob μ E ≤ 1 := by
  rw [← h.sum_one]
  exact prob_le_sum h.nonneg E

/-- The union bound for two events. -/
theorem prob_or_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E F : Ω → Prop) :
    prob μ (fun ω => E ω ∨ F ω) ≤ prob μ E + prob μ F := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ind_or_le _ _) (hμ ω)

/-- The union bound over a finite family of events. -/
theorem prob_exists_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {κ : Type*} (s : Finset κ)
    (E : κ → Ω → Prop) :
    prob μ (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, prob μ (E i) := by
  unfold prob
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
  refine ind_le_of_imp (sum_nonneg fun i _ => ind_nonneg _) ?_
  rintro ⟨i, hi, hE⟩
  calc (1 : ℝ) = ind (E i ω) := (ind_of hE).symm
    _ ≤ ∑ j ∈ s, ind (E j ω) :=
      single_le_sum (f := fun j => ind (E j ω)) (fun j _ => ind_nonneg _) hi

theorem prob_not (μ : Ω → ℝ) (E : Ω → Prop) :
    prob μ (fun ω => ¬E ω) = (∑ ω, μ ω) - prob μ E := by
  unfold prob
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [ind_not]; ring

theorem IsLaw.prob_not {μ : Ω → ℝ} (h : IsLaw μ) (E : Ω → Prop) :
    prob μ (fun ω => ¬E ω) = 1 - prob μ E := by
  rw [Tikhomirov.prob_not, h.sum_one]

/-- `prob` is bounded above uniformly in the event, for any real weight. -/
theorem prob_le_sum_abs (μ : Ω → ℝ) (E : Ω → Prop) : prob μ E ≤ ∑ ω, |μ ω| :=
  sum_le_sum fun ω _ => by
    by_cases h : E ω
    · rw [ind_of h, mul_one]; exact le_abs_self _
    · rw [ind_of_not h, mul_zero]; exact abs_nonneg _

end Prob

/-! ## Product weights -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

omit [DecidableEq ι] [∀ i, Fintype (α i)] in
theorem piW_nonneg {μ : ∀ i, α i → ℝ} (h : ∀ i a, 0 ≤ μ i a) (ω : ∀ i, α i) : 0 ≤ piW μ ω :=
  prod_nonneg fun i _ => h i (ω i)

/-- Independence in product form: the expectation of a product of functions of
distinct coordinates is the product of the expectations. -/
theorem sum_piW_mul_prod (μ f : ∀ i, α i → ℝ) :
    ∑ ω : ∀ i, α i, piW μ ω * ∏ i, f i (ω i) = ∏ i, ∑ a, μ i a * f i a := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [piW, prod_mul_distrib]

theorem sum_piW (μ : ∀ i, α i → ℝ) : ∑ ω : ∀ i, α i, piW μ ω = ∏ i, ∑ a, μ i a := by
  have h := sum_piW_mul_prod μ fun _ _ => 1
  simpa using h

/-- A product of laws is a law. -/
theorem IsLaw.pi {μ : ∀ i, α i → ℝ} (h : ∀ i, IsLaw (μ i)) : IsLaw (piW μ) where
  nonneg := piW_nonneg fun i => (h i).nonneg
  sum_one := by
    rw [sum_piW]
    exact prod_eq_one fun i _ => (h i).sum_one

/-- The marginal of a product law on one coordinate. -/
theorem prob_piW_coord {μ : ∀ i, α i → ℝ} (h : ∀ i, ∑ a, μ i a = 1) (k : ι)
    (E : α k → Prop) :
    prob (piW μ) (fun ω => E (ω k)) = prob (μ k) E := by
  classical
  let f : ∀ i, α i → ℝ := Function.update (fun _ _ => 1) k fun a => ind (E a)
  have hf : ∀ ω : ∀ i, α i, ∏ i, f i (ω i) = ind (E (ω k)) := by
    intro ω
    rw [Fintype.prod_eq_single k]
    · simp [f]
    · intro i hi
      simp [f, Function.update_of_ne hi]
  have h1 : prob (piW μ) (fun ω => E (ω k)) = ∑ ω : ∀ i, α i, piW μ ω * ∏ i, f i (ω i) :=
    sum_congr rfl fun ω _ => by rw [hf]
  rw [h1, sum_piW_mul_prod, Fintype.prod_eq_single k]
  · simp [f, prob]
  · intro i hi
    simp [f, Function.update_of_ne hi, h i]

/-- Exchange of coordinate `k` with an independent copy. -/
def swapCoord (k : ι) : ((∀ i, α i) × α k) ≃ ((∀ i, α i) × α k) where
  toFun z := (Function.update z.1 k z.2, z.1 k)
  invFun z := (Function.update z.1 k z.2, z.1 k)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

omit [∀ i, Fintype (α i)] in
theorem piW_update_mul (μ : ∀ i, α i → ℝ) (k : ι) (ω : ∀ i, α i) (a : α k) :
    piW μ (Function.update ω k a) * μ k (ω k) = piW μ ω * μ k a := by
  unfold piW
  rw [← mul_prod_erase univ (fun i => μ i (ω i)) (mem_univ k),
    ← mul_prod_erase univ (fun i => μ i (Function.update ω k a i)) (mem_univ k)]
  have h : ∏ i ∈ univ.erase k, μ i (Function.update ω k a i) = ∏ i ∈ univ.erase k, μ i (ω i) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [h, Function.update_self]
  ring

/-- Fubini for one coordinate of a product law: integrating `F` is the same as
first resampling coordinate `k` from `μ k` and then integrating. Only the
`k`-th weight has to have total mass one. -/
theorem sum_piW_update {μ : ∀ i, α i → ℝ} (k : ι) (hk : ∑ a, μ k a = 1)
    (F : (∀ i, α i) → ℝ) :
    ∑ ω, piW μ ω * F ω = ∑ ω, piW μ ω * ∑ a, μ k a * F (Function.update ω k a) := by
  let G : (∀ i, α i) × α k → ℝ := fun z => piW μ z.1 * μ k z.2 * F (Function.update z.1 k z.2)
  have h := (swapCoord (α := α) k).sum_comp G
  have he : ∀ (ω : ∀ i, α i) (a : α k), G (swapCoord k (ω, a)) = piW μ ω * μ k a * F ω := by
    intro ω a
    change piW μ (Function.update ω k a) * μ k (ω k) *
      F (Function.update (Function.update ω k a) k (ω k)) = _
    rw [piW_update_mul, Function.update_idem, Function.update_eq_self]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [he] at h
  have h2 : ∑ ω : ∀ i, α i, ∑ a, piW μ ω * μ k a * F ω = ∑ ω, piW μ ω * F ω :=
    sum_congr rfl fun ω _ => by
      rw [← sum_mul, ← mul_sum, hk, mul_one]
  rw [← h2, h]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by simp only [G]; ring

end Pi

/-! ## The Bernoulli and uniform weights are laws -/

theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

theorem sum_bern (p : ℝ) : ∑ b, bern p b = 1 := by
  simp [bern]

theorem isLaw_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLaw (bern p) :=
  ⟨bern_nonneg h0 h1, sum_bern p⟩

theorem isLaw_bernVec {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsLaw (bernVec p ι) :=
  IsLaw.pi fun _ => isLaw_bern h0 h1

theorem isLaw_bernMat {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : IsLaw (bernMat p ι κ) :=
  IsLaw.pi fun _ => isLaw_bernVec h0 h1 κ

theorem isLaw_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] : IsLaw (unif Ω) where
  nonneg _ := by unfold unif; positivity
  sum_one := by
    have h : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [unif, h]

/-- The weight of the all-zero outcome of a Bernoulli vector is `(1 - p)^n`. -/
theorem bernVec_false (p : ℝ) (ι : Type*) [Fintype ι] :
    bernVec p ι (fun _ => false) = (1 - p) ^ Fintype.card ι := by
  simp [bernVec, piW, bern]

theorem bsum_false {ι : Type*} [Fintype ι] (x : ι → ℝ) : bsum x (fun _ => false) = 0 := by
  simp [bsum, bit]

end

end Tikhomirov
