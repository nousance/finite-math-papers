module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# What a report shows when slot labels are lost inside blocks

Reports for groups of size n determine the integral of every polynomial of degree
at most n in the slot probabilities that is unchanged by renaming slots inside blocks.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostLabels

variable {ι κ : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

/-- The vectors of slot probabilities. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

def largest (c : ι → κ) : ℕ :=
  Finset.univ.sup fun i => (Finset.univ.filter fun j => c j = c i).card

def count {n : ℕ} (x : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

def alike (c : ι → κ) {n : ℕ} (x y : Fin n → ι) : Prop :=
  ∃ σ : Equiv.Perm ι, (∀ i, c (σ i) = c i) ∧ ∀ i, count x (σ i) = count y i

def chance (c : ι → κ) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) : ℝ :=
  ∑ y : Fin n → ι with alike c x y, ∏ j, p (y j)

def sameType (c : ι → κ) (p q : ι → ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, (∀ i, c (σ i) = c i) ∧ ∀ i, p (σ i) = q i

def isMixture (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex ι

def atMost (c : ι → κ) (h : ℕ) (μ : Measure (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℝ), s.card ≤ h ∧ ∀ᵐ p ∂μ, ∃ q ∈ s, sameType c q p

def report (c : ι → κ) (μ : Measure (ι → ℝ)) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∫ p, chance c x p ∂μ

def sameMixture (c : ι → κ) (μ ν : Measure (ι → ℝ)) : Prop :=
  ∀ A : Set (ι → ℝ), MeasurableSet A →
    (∀ p q, sameType c p q → p ∈ A → q ∈ A) → μ A = ν A

/-- The renamings of slots inside blocks. -/
def renamings (c : ι → κ) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∀ i, c (σ i) = c i}
  mul_mem' := by
    intro a b ha hb i
    rw [Equiv.Perm.mul_apply, ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha i
    have := ha (a⁻¹ i)
    simpa using this.symm

theorem simplex_compact : IsCompact (simplex ι) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have h : simplex ι = (⋂ i, {p : ι → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p
      simp [simplex]
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro p hp
    exact ⟨hp.1, fun i => (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans hp.2.le⟩

theorem sameType_refl (c : ι → κ) (p : ι → ℝ) : sameType c p p :=
  ⟨1, fun _ => rfl, fun _ => rfl⟩

theorem sameType_symm {c : ι → κ} {p q : ι → ℝ} (h : sameType c p q) : sameType c q p := by
  obtain ⟨σ, hc, hp⟩ := h
  exact ⟨σ⁻¹, (renamings c).inv_mem hc, fun i => by rw [← hp]; simp⟩

theorem sameType_trans {c : ι → κ} {p q r : ι → ℝ} (h : sameType c p q) (k : sameType c q r) :
    sameType c p r := by
  obtain ⟨σ, hc, hp⟩ := h
  obtain ⟨τ, hd, hq⟩ := k
  exact ⟨σ * τ, (renamings c).mul_mem hc hd, fun i => by rw [Equiv.Perm.mul_apply, hp, hq]⟩

/-- The probability of one result of the trials, added up over all renamings. -/
def average (c : ι → κ) {n : ℕ} (y : Fin n → ι) (p : ι → ℝ) : ℝ :=
  ∑ σ : renamings c, ∏ j, p (σ.1 (y j))

theorem prod_count {n : ℕ} (y : Fin n → ι) (p : ι → ℝ) :
    ∏ j, p (y j) = ∏ i, p i ^ count y i := by
  rw [← Finset.prod_fiberwise (s := univ) (g := y)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => p i) (by simp +contextual), Finset.prod_const, count]

theorem average_alike {c : ι → κ} {n : ℕ} {x y : Fin n → ι} (h : alike c x y) (p : ι → ℝ) :
    average c x p = average c y p := by
  obtain ⟨σ, hc, hn⟩ := h
  unfold average
  rw [← Equiv.sum_comp (Equiv.mulRight (⟨σ, hc⟩ : renamings c)⁻¹)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [prod_count x (fun i => p (((Equiv.mulRight (⟨σ, hc⟩ : renamings c)⁻¹) τ).1 i)),
    prod_count y (fun i => p (τ.1 i)), ← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hn]
  simp

theorem alike_refl (c : ι → κ) {n : ℕ} (x : Fin n → ι) : alike c x x :=
  ⟨1, fun _ => rfl, fun _ => rfl⟩

theorem count_rename {n : ℕ} (σ : Equiv.Perm ι) (x : Fin n → ι) (i : ι) :
    count (fun j => σ (x j)) (σ i) = count x i := by
  simp [count]

theorem alike_rename (c : ι → κ) {n : ℕ} (x y : Fin n → ι) (σ : renamings c) :
    alike c x (fun j => σ.1 (y j)) ↔ alike c x y := by
  constructor
  · rintro ⟨τ, hc, hn⟩
    exact ⟨τ * σ.1, (renamings c).mul_mem hc σ.2, fun i => by
      rw [Equiv.Perm.mul_apply, hn, count_rename]⟩
  · rintro ⟨τ, hc, hn⟩
    refine ⟨τ * σ.1⁻¹, (renamings c).mul_mem hc ((renamings c).inv_mem σ.2), fun i => ?_⟩
    rw [Equiv.Perm.mul_apply, hn, ← count_rename σ.1]
    simp

/-- The number of results with the same report. -/
def size (c : ι → κ) {n : ℕ} (x : Fin n → ι) : ℕ :=
  (univ.filter fun y : Fin n → ι => alike c x y).card

theorem size_pos (c : ι → κ) {n : ℕ} (x : Fin n → ι) : 0 < size c x :=
  Finset.card_pos.mpr ⟨x, by simp [alike_refl]⟩

/-- A report has the averaged probability of any of its results, up to a positive constant. -/
theorem size_mul_average (c : ι → κ) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) :
    (size c x : ℝ) * average c x p = Fintype.card (renamings c) * chance c x p := by
  have h1 : ∑ y : Fin n → ι with alike c x y, average c y p = size c x * average c x p := by
    rw [Finset.sum_congr rfl (g := fun _ => average c x p)
      (fun y hy => (average_alike (Finset.mem_filter.mp hy).2 p).symm)]
    simp [size]
  rw [← h1]
  unfold average
  rw [Finset.sum_comm]
  have h2 (σ : renamings c) :
      ∑ y : Fin n → ι with alike c x y, ∏ j, p (σ.1 (y j)) = chance c x p := by
    unfold chance
    refine Finset.sum_nbij' (fun y j => σ.1 (y j)) (fun y j => σ.1⁻¹ (y j)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simpa [alike_rename] using hy
    · intro y hy
      have := alike_rename c x y σ⁻¹
      simpa [← this] using hy
    · intro y _
      simp
    · intro y _
      simp
    · intro y _
      rfl
  simp [h2]

theorem chance_eq (c : ι → κ) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) :
    chance c x p = size c x / Fintype.card (renamings c) * average c x p := by
  have h : (Fintype.card (renamings c) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [div_mul_eq_mul_div, size_mul_average, mul_div_cancel_left₀ _ h]

theorem average_eq (c : ι → κ) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) :
    average c x p = Fintype.card (renamings c) / size c x * chance c x p := by
  have h : (size c x : ℝ) ≠ 0 := by exact_mod_cast (size_pos c x).ne'
  rw [div_mul_eq_mul_div, ← size_mul_average, mul_div_cancel_left₀ _ h]

theorem average_continuous (c : ι → κ) {n : ℕ} (x : Fin n → ι) : Continuous (average c x) := by
  unfold average
  fun_prop

theorem integrable {μ : Measure (ι → ℝ)} (hμ : isMixture μ) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  have := hμ.1
  have h : μ.restrict (simplex ι) = μ := Measure.restrict_eq_self_of_ae_mem hμ.2
  rw [← h]
  exact hf.continuousOn.integrableOn_compact (simplex_compact)

/-- On probability vectors one more trial can be added and summed out. -/
theorem average_snoc (c : ι → κ) {n : ℕ} (y : Fin n → ι) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    average c y p = ∑ i, average c (Fin.snoc y i : Fin (n+1) → ι) p := by
  unfold average
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.mul_sum, Equiv.sum_comp σ.1 p, hp.2, mul_one]

/-- Equal report laws for size n give equal averages for every size up to n. -/
theorem averages {c : ι → κ} {μ ν : Measure (ι → ℝ)} (hμ : isMixture μ) (hν : isMixture ν)
    {n : ℕ} (h : ∀ x : Fin n → ι, report c μ x = report c ν x) {m : ℕ} (hm : m ≤ n) :
    ∀ y : Fin m → ι, ∫ p, average c y p ∂μ = ∫ p, average c y p ∂ν := by
  induction hm using Nat.decreasingInduction with
  | self =>
    intro y
    simp only [average_eq, integral_const_mul]
    exact congrArg _ (h y)
  | of_succ k _ ih =>
    intro y
    have e {ρ : Measure (ι → ℝ)} (hρ : isMixture ρ) : ∫ p, average c y p ∂ρ =
        ∑ i, ∫ p, average c (Fin.snoc y i : Fin (k+1) → ι) p ∂ρ := by
      rw [← integral_finsetSum _ (fun i _ => integrable hρ (average_continuous c _))]
      exact integral_congr_ae (hρ.2.mono fun p hp => average_snoc c y hp)
    rw [e hμ, e hν]
    exact Finset.sum_congr rfl fun i _ => ih _

/-- Every monomial comes from some result of the trials. -/
theorem monomial_trials (m : ι → ℕ) :
    ∃ y : Fin (∑ i, m i) → ι, ∀ p : ι → ℝ, ∏ j, p (y j) = ∏ i, p i ^ m i := by
  have e : Fin (∑ i, m i) ≃ Σ i, Fin (m i) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun j => (e j).1, fun p => ?_⟩
  rw [Equiv.prod_comp e (fun s => p s.1), Fintype.prod_sigma]
  simp

/-- Lemma 1 of the note, in the direction that the upper bounds need. -/
theorem polynomials {c : ι → κ} {μ ν : Measure (ι → ℝ)} (hμ : isMixture μ) (hν : isMixture ν)
    {n : ℕ} (h : ∀ x : Fin n → ι, report c μ x = report c ν x)
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ n)
    (inv : ∀ p q, sameType c p q → MvPolynomial.eval p P = MvPolynomial.eval q P) :
    ∫ p, MvPolynomial.eval p P ∂μ = ∫ p, MvPolynomial.eval p P ∂ν := by
  have hG : (Fintype.card (renamings c) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e (p : ι → ℝ) : (Fintype.card (renamings c) : ℝ) * MvPolynomial.eval p P =
      ∑ m ∈ P.support, P.coeff m * ∑ σ : renamings c, ∏ i, p (σ.1 i) ^ m i := by
    have : ∑ σ : renamings c, MvPolynomial.eval (fun i => p (σ.1 i)) P =
        Fintype.card (renamings c) * MvPolynomial.eval p P := by
      rw [Finset.sum_congr rfl (g := fun _ => MvPolynomial.eval p P)
        (fun σ _ => (inv p _ ⟨σ.1, σ.2, fun _ => rfl⟩).symm)]
      simp
    rw [← this]
    simp only [MvPolynomial.eval_eq', Finset.mul_sum]
    exact Finset.sum_comm
  have key {ρ : Measure (ι → ℝ)} (hρ : isMixture ρ) :
      (Fintype.card (renamings c) : ℝ) * ∫ p, MvPolynomial.eval p P ∂ρ =
      ∑ m ∈ P.support, P.coeff m *
        ∫ p, average c (Classical.choose (monomial_trials (m : ι → ℕ))) p ∂ρ := by
    rw [← integral_const_mul]
    simp only [e]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun p => ?_)
      exact Finset.sum_congr rfl fun σ _ =>
        (Classical.choose_spec (monomial_trials (m : ι → ℕ)) (fun i => p (σ.1 i))).symm
    · intro m _
      exact integrable hρ (by fun_prop)
  apply mul_left_cancel₀ hG
  rw [key hμ, key hν]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  apply averages hμ hν h
  have := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  exact this.trans hP

end LostLabels
