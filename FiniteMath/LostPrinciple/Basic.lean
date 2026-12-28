module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-!
# Laws with few atoms and reports of finite size

A law on a compact metric space K is a probability measure. A report of size n shows
of a law exactly the integrals of the functions in `A n`, where `A 0 ⊆ A 1 ⊆ …` are
finite-dimensional spaces of continuous real functions that multiply like polynomials
of degree at most n. Two laws on finitely many points that give the same report are the
same thing as a weight on these points that every member of `A n` integrates to zero.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostPrinciple

variable {K : Type*} [TopologicalSpace K]

/-- The spaces `A n` grow, contain the constants, have finite dimension and multiply
like polynomials of degree at most n. -/
structure Report (A : ℕ → Submodule ℝ C(K, ℝ)) : Prop where
  finite (n : ℕ) : FiniteDimensional ℝ (A n)
  mono : Monotone A
  one : 1 ∈ A 0
  mul (i j : ℕ) (f g : C(K, ℝ)) : f ∈ A i → g ∈ A j → f * g ∈ A (i + j)

/-- The members of `A d` separate the points of K. -/
def separates (A : ℕ → Submodule ℝ C(K, ℝ)) (d : ℕ) : Prop :=
  ∀ x y : K, x ≠ y → ∃ f ∈ A d, f x ≠ f y

/-- On C every member of every `A n` is a polynomial of degree at most n/β in one
and the same member of `A β`. -/
def inLine (A : ℕ → Submodule ℝ C(K, ℝ)) (β : ℕ) (C : Set K) : Prop :=
  ∃ f ∈ A β, ∀ n : ℕ, ∀ g ∈ A n, ∃ q : Polynomial ℝ,
    q.natDegree ≤ n / β ∧ ∀ x ∈ C, g x = q.eval (f x)

namespace Report

variable {A : ℕ → Submodule ℝ C(K, ℝ)}

theorem const (hA : Report A) (n : ℕ) (c : ℝ) : c • (1 : C(K, ℝ)) ∈ A n :=
  (A n).smul_mem c (hA.mono (Nat.zero_le n) hA.one)

theorem shift (hA : Report A) {n : ℕ} {f : C(K, ℝ)} (hf : f ∈ A n) (c : ℝ) :
    f - c • 1 ∈ A n :=
  (A n).sub_mem hf (hA.const n c)

/-- A product of k members of `A d` lies in `A (d*k)`. -/
theorem prod (hA : Report A) {ι : Type*} {d : ℕ} {f : ι → C(K, ℝ)} (s : Finset ι)
    (hf : ∀ i ∈ s, f i ∈ A d) : ∏ i ∈ s, f i ∈ A (d * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using hA.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_add, Nat.mul_one,
      Nat.add_comm]
    exact hA.mul _ _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem pow (hA : Report A) {d : ℕ} {f : C(K, ℝ)} (hf : f ∈ A d) (k : ℕ) :
    f ^ k ∈ A (d * k) := by
  simpa using hA.prod (range k) (f := fun _ => f) fun _ _ => hf

end Report

variable [MeasurableSpace K]

/-- The two laws give the same report of size n. -/
def agree (A : ℕ → Submodule ℝ C(K, ℝ)) (n : ℕ) (μ ν : Measure K) : Prop :=
  ∀ f ∈ A n, ∫ x, f x ∂μ = ∫ x, f x ∂ν

/-- The law is carried by at most h points. -/
def atMost (h : ℕ) (μ : Measure K) : Prop :=
  ∃ s : Finset K, s.card ≤ h ∧ ∀ᵐ x ∂μ, x ∈ s

/-- Reports of size n tell any two laws with at most h atoms apart. -/
def tellsBounded (A : ℕ → Submodule ℝ C(K, ℝ)) (h n : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → atMost h ν → agree A n μ ν → μ = ν

/-- Reports of size n tell every law with at most h atoms apart from every other law. -/
def tellsAny (A : ℕ → Submodule ℝ C(K, ℝ)) (h n : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → agree A n μ ν → μ = ν

/-! ### From laws to weights -/

theorem integrable [CompactSpace K] [OpensMeasurableSpace K] (f : C(K, ℝ)) (μ : Measure K)
    [IsFiniteMeasure μ] : Integrable (fun x => f x) μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral for a law on finitely many points is a finite sum. -/
theorem integral_atoms [CompactSpace K] [OpensMeasurableSpace K] [MeasurableSingletonClass K]
    {μ : Measure K} [IsFiniteMeasure μ] {Z : Finset K} (hμ : ∀ᵐ x ∂μ, x ∈ Z) (f : C(K, ℝ)) :
    ∫ x, f x ∂μ = ∑ x ∈ Z, μ.real {x} * f x := by
  have r : μ.restrict (Z : Set K) = μ := Measure.restrict_eq_self_of_ae_mem hμ
  rw [← r, setIntegral_finset _ (integrable f μ).integrableOn, r]
  rfl

omit [TopologicalSpace K] in
/-- A law on finitely many points is determined by the masses of these points. -/
theorem eq_of_atoms [MeasurableSingletonClass K] {μ ν : Measure K} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {Z : Finset K} (hμ : ∀ᵐ x ∂μ, x ∈ Z) (hν : ∀ᵐ x ∂ν, x ∈ Z)
    (h : ∀ x ∈ Z, μ.real {x} = ν.real {x}) : μ = ν := by
  ext B _
  have k {ρ : Measure K} (hρ : ∀ᵐ x ∂ρ, x ∈ Z) : ρ B = ∑ x ∈ Z.filter (· ∈ B), ρ {x} := by
    rw [sum_measure_singleton, ← measure_inter_conull (s := B) (t := (Z : Set K)) hρ]
    congr 1
    ext x
    simp [and_comm]
  rw [k hμ, k hν]
  exact Finset.sum_congr rfl fun x hx =>
    (measureReal_eq_measureReal_iff).mp (h x (Finset.mem_filter.mp hx).1)

/-! ### From weights to laws -/

/-- The law with mass v x at the points x of C. -/
def masses (C : Finset K) (v : K → ℝ) : Measure K :=
  ∑ x ∈ C, ENNReal.ofReal (v x) • Measure.dirac x

omit [TopologicalSpace K] in
theorem masses_law {C : Finset K} {v : K → ℝ} (hv : ∀ x ∈ C, 0 ≤ v x) (tv : ∑ x ∈ C, v x = 1) :
    IsProbabilityMeasure (masses C v) := by
  refine ⟨?_⟩
  simp only [masses, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hv, tv, ENNReal.ofReal_one]

omit [TopologicalSpace K] in
theorem masses_carried [MeasurableSingletonClass K] {C D : Finset K} {v : K → ℝ}
    (h : ∀ x ∈ C, x ∉ D → v x ≤ 0) : ∀ᵐ x ∂masses C v, x ∈ D := by
  rw [ae_iff]
  simp only [masses, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases k : x ∈ D
  · simp [k]
  · rw [ENNReal.ofReal_of_nonpos (h x hx k), zero_mul]

theorem masses_integral [CompactSpace K] [OpensMeasurableSpace K] [MeasurableSingletonClass K]
    {C : Finset K} {v : K → ℝ} (hv : ∀ x ∈ C, 0 ≤ v x) (f : C(K, ℝ)) :
    ∫ x, f x ∂masses C v = ∑ x ∈ C, v x * f x := by
  unfold masses
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hv x hx), smul_eq_mul]
  · intro x _
    exact (integrable f _).smul_measure ENNReal.ofReal_ne_top

/-- The positive and the negative part of a weight of total 0, after scaling, are two
different laws. They agree on every function that the weight integrates to zero. -/
theorem laws_of_weight [CompactSpace K] [OpensMeasurableSpace K] [MeasurableSingletonClass K]
    {C : Finset K} {w : K → ℝ} (total : ∑ x ∈ C, w x = 0) (nz : ∃ x ∈ C, w x ≠ 0) :
    ∃ μ ν : Measure K, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ᵐ x ∂μ, x ∈ C.filter fun x => 0 < w x) ∧ (∀ᵐ x ∂ν, x ∈ C.filter fun x => w x < 0) ∧
      ∀ f : C(K, ℝ), ∑ x ∈ C, w x * f x = 0 → ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  set S := ∑ x ∈ C, max (w x) 0 with hS
  have split (x : K) : max (w x) 0 - max (-w x) 0 = w x := by
    rcases le_total (w x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have hS' : ∑ x ∈ C, max (-w x) 0 = S := by
    have : ∑ x ∈ C, (max (w x) 0 - max (-w x) 0) = 0 := by simpa only [split] using total
    rw [Finset.sum_sub_distrib] at this
    linarith
  have pos : 0 < S := by
    obtain ⟨x, hx, hw⟩ := nz
    rcases lt_or_gt_of_ne hw with h | h
    · rw [← hS']
      exact Finset.sum_pos' (fun _ _ => le_max_right _ _)
        ⟨x, hx, lt_max_of_lt_left (neg_pos.mpr h)⟩
    · exact Finset.sum_pos' (fun _ _ => le_max_right _ _) ⟨x, hx, lt_max_of_lt_left h⟩
  have p0 (x : K) (_ : x ∈ C) : 0 ≤ max (w x) 0 / S := div_nonneg (le_max_right _ _) pos.le
  have q0 (x : K) (_ : x ∈ C) : 0 ≤ max (-w x) 0 / S := div_nonneg (le_max_right _ _) pos.le
  have lμ : IsProbabilityMeasure (masses C fun x => max (w x) 0 / S) :=
    masses_law p0 (by rw [← Finset.sum_div, ← hS, div_self pos.ne'])
  have lν : IsProbabilityMeasure (masses C fun x => max (-w x) 0 / S) :=
    masses_law q0 (by rw [← Finset.sum_div, hS', div_self pos.ne'])
  have cμ : ∀ᵐ x ∂masses C (fun x => max (w x) 0 / S), x ∈ C.filter fun x => 0 < w x := by
    refine masses_carried fun x hx k => ?_
    have : w x ≤ 0 := not_lt.mp fun h => k (Finset.mem_filter.mpr ⟨hx, h⟩)
    rw [max_eq_right this, zero_div]
  have cν : ∀ᵐ x ∂masses C (fun x => max (-w x) 0 / S), x ∈ C.filter fun x => w x < 0 := by
    refine masses_carried fun x hx k => ?_
    have : 0 ≤ w x := not_lt.mp fun h => k (Finset.mem_filter.mpr ⟨hx, h⟩)
    rw [max_eq_right (neg_nonpos.mpr this), zero_div]
  refine ⟨_, _, lμ, lν, fun e => ?_, cμ, cν, fun f hf => ?_⟩
  · rw [← e] at cν
    obtain ⟨x, h1, h2⟩ := (cμ.and cν).exists
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  · rw [masses_integral p0, masses_integral q0, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have t (x : K) : max (w x) 0 / S * f x - max (-w x) 0 / S * f x = w x * f x / S := by
      rw [← sub_mul, ← sub_div, split]
      ring
    simp only [t]
    rw [← Finset.sum_div, hf, zero_div]

end LostPrinciple
