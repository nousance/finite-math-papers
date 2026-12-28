module

public import FiniteMath.LostLabels.Average
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# What a report shows when the starting point of a cycle is lost

The slots are the integers modulo m. Reports for groups of size n determine the integral
of every polynomial of degree at most n in the slot probabilities that is unchanged by
cyclic shifts.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostCycle

variable {m : ℕ} [NeZero m]
set_option linter.unusedSectionVars false

/-- The vectors of slot probabilities. -/
def simplex (m : ℕ) [NeZero m] : Set (ZMod m → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

def count {n : ℕ} (x : Fin n → ZMod m) (i : ZMod m) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

def alike {n : ℕ} (x y : Fin n → ZMod m) : Prop :=
  ∃ a : ZMod m, ∀ i, count x (i + a) = count y i

def chance {n : ℕ} (x : Fin n → ZMod m) (p : ZMod m → ℝ) : ℝ :=
  ∑ y : Fin n → ZMod m with alike x y, ∏ j, p (y j)

def sameType (p q : ZMod m → ℝ) : Prop :=
  ∃ a : ZMod m, ∀ i, p (i + a) = q i

def isMixture (μ : Measure (ZMod m → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex m

def atMost (h : ℕ) (μ : Measure (ZMod m → ℝ)) : Prop :=
  ∃ s : Finset (ZMod m → ℝ), s.card ≤ h ∧ ∀ᵐ p ∂μ, ∃ q ∈ s, sameType q p

def report (μ : Measure (ZMod m → ℝ)) {n : ℕ} (x : Fin n → ZMod m) : ℝ :=
  ∫ p, chance x p ∂μ

def sameMixture (μ ν : Measure (ZMod m → ℝ)) : Prop :=
  ∀ A : Set (ZMod m → ℝ), MeasurableSet A →
    (∀ p q, sameType p q → p ∈ A → q ∈ A) → μ A = ν A

theorem sameType_refl (p : ZMod m → ℝ) : sameType p p :=
  ⟨0, fun i => by rw [add_zero]⟩

theorem sameType_symm {p q : ZMod m → ℝ} (h : sameType p q) : sameType q p := by
  obtain ⟨a, ha⟩ := h
  exact ⟨-a, fun i => by rw [← ha, neg_add_cancel_right]⟩

theorem sameType_trans {p q r : ZMod m → ℝ} (h : sameType p q) (k : sameType q r) :
    sameType p r := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨b + a, fun i => by rw [← add_assoc, ha, hb]⟩

/-- A shift of a vector of slot probabilities is one too. -/
theorem simplex_same {p q : ZMod m → ℝ} (h : sameType p q) (hp : p ∈ simplex m) :
    q ∈ simplex m := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun i => ha i ▸ hp.1 _, ?_⟩
  rw [← hp.2, ← Equiv.sum_comp (Equiv.addRight a) p]
  exact Finset.sum_congr rfl fun i _ => (ha i).symm

/-- The probability of one result of the trials, added up over all shifts. -/
def average {n : ℕ} (y : Fin n → ZMod m) (p : ZMod m → ℝ) : ℝ :=
  ∑ a : ZMod m, ∏ j, p (y j + a)

theorem prod_count {n : ℕ} (y : Fin n → ZMod m) (p : ZMod m → ℝ) :
    ∏ j, p (y j) = ∏ i, p i ^ count y i := by
  rw [← Finset.prod_fiberwise (s := univ) (g := y)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => p i) (by simp +contextual), Finset.prod_const, count]

theorem average_alike {n : ℕ} {x y : Fin n → ZMod m} (h : alike x y) (p : ZMod m → ℝ) :
    average x p = average y p := by
  obtain ⟨a, ha⟩ := h
  unfold average
  rw [← Equiv.sum_comp (Equiv.addRight (-a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [prod_count x (fun i => p (i + Equiv.addRight (-a) b)), prod_count y (fun i => p (i + b)),
    ← Equiv.prod_comp (Equiv.addRight a)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, ha]
  congr 2
  ring

theorem alike_refl {n : ℕ} (x : Fin n → ZMod m) : alike x x :=
  ⟨0, fun i => by rw [add_zero]⟩

theorem count_shift {n : ℕ} (a : ZMod m) (x : Fin n → ZMod m) (i : ZMod m) :
    count (fun j => x j + a) (i + a) = count x i := by
  simp [count]

theorem alike_shift {n : ℕ} (x y : Fin n → ZMod m) (a : ZMod m) :
    alike x (fun j => y j + a) ↔ alike x y := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨a + b, fun i => by rw [← add_assoc, hb, count_shift]⟩
  · rintro ⟨b, hb⟩
    refine ⟨-a + b, fun i => ?_⟩
    rw [← add_assoc, hb, ← count_shift a, neg_add_cancel_right]

/-- The number of results with the same report. -/
def size {n : ℕ} (x : Fin n → ZMod m) : ℕ :=
  (univ.filter fun y : Fin n → ZMod m => alike x y).card

theorem size_pos {n : ℕ} (x : Fin n → ZMod m) : 0 < size x :=
  Finset.card_pos.mpr ⟨x, by simp [alike_refl]⟩

/-- A report has the averaged probability of any of its results, up to a positive constant. -/
theorem size_mul_average {n : ℕ} (x : Fin n → ZMod m) (p : ZMod m → ℝ) :
    (size x : ℝ) * average x p = m * chance x p := by
  have h1 : ∑ y : Fin n → ZMod m with alike x y, average y p = size x * average x p := by
    rw [Finset.sum_congr rfl (g := fun _ => average x p)
      (fun y hy => (average_alike (Finset.mem_filter.mp hy).2 p).symm)]
    simp [size]
  rw [← h1]
  unfold average
  rw [Finset.sum_comm]
  have h2 (a : ZMod m) :
      ∑ y : Fin n → ZMod m with alike x y, ∏ j, p (y j + a) = chance x p := by
    unfold chance
    refine Finset.sum_nbij' (fun y j => y j + a) (fun y j => y j + -a) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simpa [alike_shift] using hy
    · intro y hy
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, alike_shift] using hy
    · intro y _
      simp
    · intro y _
      simp
    · intro y _
      rfl
  simp [h2, ZMod.card]

theorem m_ne_zero : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m

theorem chance_eq {n : ℕ} (x : Fin n → ZMod m) (p : ZMod m → ℝ) :
    chance x p = size x / m * average x p := by
  rw [div_mul_eq_mul_div, size_mul_average, mul_div_cancel_left₀ _ m_ne_zero]

theorem average_eq {n : ℕ} (x : Fin n → ZMod m) (p : ZMod m → ℝ) :
    average x p = m / size x * chance x p := by
  have h : (size x : ℝ) ≠ 0 := by exact_mod_cast (size_pos x).ne'
  rw [div_mul_eq_mul_div, ← size_mul_average, mul_div_cancel_left₀ _ h]

theorem average_continuous {n : ℕ} (x : Fin n → ZMod m) : Continuous (average x) := by
  unfold average
  fun_prop

theorem integrable {μ : Measure (ZMod m → ℝ)} (hμ : isMixture μ) {f : (ZMod m → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  LostLabels.integrable (ι := ZMod m) hμ hf

/-- On probability vectors one more trial can be added and summed out. -/
theorem average_snoc {n : ℕ} (y : Fin n → ZMod m) {p : ZMod m → ℝ} (hp : p ∈ simplex m) :
    average y p = ∑ i, average (Fin.snoc y i : Fin (n+1) → ZMod m) p := by
  unfold average
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have e : ∑ i, p (i + a) = 1 := by
    rw [← hp.2]
    exact Equiv.sum_comp (Equiv.addRight a) p
  rw [← Finset.mul_sum, e, mul_one]

/-- Equal report laws for size n give equal averages for every size up to n. -/
theorem averages {μ ν : Measure (ZMod m → ℝ)} (hμ : isMixture μ) (hν : isMixture ν)
    {n : ℕ} (h : ∀ x : Fin n → ZMod m, report μ x = report ν x) {k : ℕ} (hk : k ≤ n) :
    ∀ y : Fin k → ZMod m, ∫ p, average y p ∂μ = ∫ p, average y p ∂ν := by
  induction hk using Nat.decreasingInduction with
  | self =>
    intro y
    simp only [average_eq, integral_const_mul]
    exact congrArg _ (h y)
  | of_succ k _ ih =>
    intro y
    have e {ρ : Measure (ZMod m → ℝ)} (hρ : isMixture ρ) : ∫ p, average y p ∂ρ =
        ∑ i, ∫ p, average (Fin.snoc y i : Fin (k+1) → ZMod m) p ∂ρ := by
      rw [← integral_finsetSum _ (fun i _ => integrable hρ (average_continuous _))]
      exact integral_congr_ae (hρ.2.mono fun p hp => average_snoc y hp)
    rw [e hμ, e hν]
    exact Finset.sum_congr rfl fun i _ => ih _

/-- Equal reports of size n give equal integrals of every polynomial of degree at most n
that is unchanged by shifts. -/
theorem polynomials {μ ν : Measure (ZMod m → ℝ)} (hμ : isMixture μ) (hν : isMixture ν)
    {n : ℕ} (h : ∀ x : Fin n → ZMod m, report μ x = report ν x)
    (P : MvPolynomial (ZMod m) ℝ) (hP : P.totalDegree ≤ n)
    (inv : ∀ p q, sameType p q → MvPolynomial.eval p P = MvPolynomial.eval q P) :
    ∫ p, MvPolynomial.eval p P ∂μ = ∫ p, MvPolynomial.eval p P ∂ν := by
  have e (p : ZMod m → ℝ) : (m : ℝ) * MvPolynomial.eval p P =
      ∑ s ∈ P.support, P.coeff s * ∑ a : ZMod m, ∏ i, p (i + a) ^ s i := by
    have : ∑ a : ZMod m, MvPolynomial.eval (fun i => p (i + a)) P =
        m * MvPolynomial.eval p P := by
      rw [Finset.sum_congr rfl (g := fun _ => MvPolynomial.eval p P)
        (fun a _ => (inv p _ ⟨a, fun _ => rfl⟩).symm)]
      simp [ZMod.card]
    rw [← this]
    simp only [MvPolynomial.eval_eq', Finset.mul_sum]
    exact Finset.sum_comm
  have key {ρ : Measure (ZMod m → ℝ)} (hρ : isMixture ρ) :
      (m : ℝ) * ∫ p, MvPolynomial.eval p P ∂ρ =
      ∑ s ∈ P.support, P.coeff s *
        ∫ p, average (Classical.choose (LostLabels.monomial_trials (s : ZMod m → ℕ))) p ∂ρ := by
    rw [← integral_const_mul]
    simp only [e]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun p => ?_)
      exact Finset.sum_congr rfl fun a _ =>
        (Classical.choose_spec (LostLabels.monomial_trials (s : ZMod m → ℕ))
          (fun i => p (i + a))).symm
    · intro s _
      exact integrable hρ (by fun_prop)
  apply mul_left_cancel₀ (m_ne_zero (m := m))
  rw [key hμ, key hν]
  refine Finset.sum_congr rfl fun s hs => ?_
  congr 1
  apply averages hμ hν h
  have := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  exact this.trans hP

end LostCycle
