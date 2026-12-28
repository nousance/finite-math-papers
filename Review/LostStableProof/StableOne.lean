module

public import Review.LostStableProof.Distance
public import Review.LostStableProof.Cuts
public import Review.LostStableProof.Transport
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Two mixtures with at most h types
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostTypes
open LostStable

variable {ι : Type*} [Fintype ι]

/-- The Wasserstein distance: the least mean distance of types over all couplings. -/
def wasserstein (G : Subgroup (Equiv.Perm ι)) (μ ν : Measure (Types G)) : ℝ≥0∞ :=
  ⨅ (π : Measure (Types G × Types G)) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν),
    ∫⁻ z, ENNReal.ofReal (typeDist G z.1 z.2) ∂π

variable {κ : Type*} {c : ι → κ}

/-- Different types have positive distance. -/
theorem typeDist_eq_zero {G : Subgroup (Equiv.Perm ι)} {s t : Types G} (h : typeDist G s t ≤ 0) :
    s = t := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G s
  obtain ⟨q, rfl, e⟩ := typeDist_attained p t
  rw [e] at h
  exact congrArg _ (Subtype.ext (dist_le_zero.mp h))

/-- Types with close coordinates are close. -/
theorem far_bound (hb : 0 < LostLabels.largest c) (s t : Types (LostLabels.renamings c)) :
    typeDist _ s t ≤ 4 * LostLabels.largest c *
      (far (coordinate c) s t)^(1/(LostLabels.largest c:ℝ)) := by
  obtain ⟨p, rfl⟩ := typeOf_surjective _ s
  obtain ⟨q, rfl⟩ := typeOf_surjective _ t
  refine roots_bound hb p q (far_nonneg _ _) fun i j h1 h2 => ?_
  have := far_le (e := coordinate c) (typeOf _ p) (typeOf _ q)
    (i, ⟨j-1, by have := LostLabels.block_le c i; omega⟩)
  rw [coordinate_apply, coordinate_apply] at this
  simpa only [Nat.sub_add_cancel h1] using this

theorem block_separates (hb : 0 < LostLabels.largest c) :
    LostPrinciple.separates (shown (LostLabels.renamings c)) (LostLabels.largest c) := by
  intro x y ne
  by_contra! H
  apply ne
  refine typeDist_eq_zero ((far_bound hb x y).trans (le_of_eq ?_))
  have : far (coordinate c) x y = 0 := by
    unfold far
    rw [dist_eq_zero]
    exact funext fun i => H _ (coordinate_shown i)
  rw [this, Real.zero_rpow (by positivity), mul_zero]

/-- A plan on a finite set bounds the Wasserstein distance. -/
theorem wasserstein_le {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)]
    {μ ν : Measure (Types G)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    {π : Types G → Types G → ℝ} (plan : Plan S (fun x => μ.real {x}) (fun x => ν.real {x}) π) :
    wasserstein G μ ν ≤ ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ S, π x y * typeDist G x y) := by
  let ρ : Measure (Types G × Types G) :=
    ∑ z ∈ S ×ˢ S, ENNReal.ofReal (π z.1 z.2) • Measure.dirac z
  have marg {ν : Measure (Types G)} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ S)
      {f : Types G × Types G → Types G} (hf : Measurable f)
      (h : ∀ x ∈ S, ∑ z ∈ S ×ˢ S, π z.1 z.2 * (if f z = x then 1 else 0) = ν.real {x})
      (maps : ∀ z ∈ S ×ˢ S, f z ∈ S) : ρ.map f = ν := by
    have app (A : Set (Types G)) (hA : MeasurableSet A) : ρ.map f A =
        ∑ z ∈ S ×ˢ S, ENNReal.ofReal (π z.1 z.2) * A.indicator 1 (f z) := by
      rw [Measure.map_apply hf hA]
      simp only [ρ, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Measure.dirac_apply' _ (hf hA)]
      rfl
    have single (x) (hx : x ∈ S) : ρ.map f {x} = ν {x} := by
      rw [app _ (measurableSet_singleton _), ← ENNReal.ofReal_toReal (measure_ne_top ν {x})]
      change _ = ENNReal.ofReal (ν.real {x})
      rw [← h x hx, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases k : f z = x <;> simp [k]
      · intro z _
        exact mul_nonneg (plan.nonneg _ _) (by split_ifs <;> simp)
    have ae : ∀ᵐ x ∂ρ.map f, x ∈ S := by
      rw [ae_iff]
      change ρ.map f ((S : Set (Types G))ᶜ) = 0
      rw [app _ (Finset.measurableSet S).compl]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [Set.indicator_of_notMem (by simpa using maps z hz), mul_zero]
    have : IsFiniteMeasure (ρ.map f) := by
      refine ⟨?_⟩
      rw [app _ MeasurableSet.univ]
      exact ENNReal.sum_lt_top.mpr fun z _ => by simp [ENNReal.ofReal_lt_top]
    exact LostPrinciple.eq_of_atoms ae hν fun x hx => by
      rw [Measure.real, single x hx]; rfl
  have m1 : ρ.map Prod.fst = μ := by
    refine marg hμ measurable_fst (fun x hx => ?_) fun z hz => (Finset.mem_product.mp hz).1
    rw [Finset.sum_product, ← plan.left x hx]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd hx h)]
    simp
  have m2 : ρ.map Prod.snd = ν := by
    refine marg hν measurable_snd (fun x hx => ?_) fun z hz => (Finset.mem_product.mp hz).2
    rw [Finset.sum_product_right, ← plan.right x hx]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd hx h)]
    simp
  refine (iInf₂_le ρ ⟨m1, m2⟩).trans ?_
  · simp only [ρ]
    rw [lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [← Finset.sum_product', ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg (plan.nonneg _ _) (typeDist_nonneg _ _)]
    exact Finset.sum_le_sum fun z _ => (ENNReal.ofReal_mul (plan.nonneg _ _)).ge

/-- Constant for the coordinates: products of at most k of them. -/
theorem words_bound (c : ι → κ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ)
    (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
    (_ : IsProbabilityMeasure ν), LostLabels.largest c * k ≤ n →
      ∀ w : List (ι × Fin (LostLabels.largest c)), w.length ≤ k →
        |difference μ ν (w.map (coordinate c)).prod| ≤ C * variation _ n μ ν := by
  have mem (w : List (ι × Fin (LostLabels.largest c))) :
      (w.map (coordinate c)).prod ∈ shown (LostLabels.renamings c) (LostLabels.largest c * w.length) := by
    induction w with
    | nil => simpa using (shown_report _).one
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, mul_add, mul_one, add_comm]
      exact (shown_report _).mul _ _ _ _ (coordinate_shown a) ih
  choose C C0 hC using fun w => shown_bound (LostLabels.renamings c) (mem w)
  have fin : {w : List (ι × Fin (LostLabels.largest c)) | w.length ≤ k}.Finite :=
    List.finite_length_le _ k
  refine ⟨∑ w ∈ fin.toFinset, C w, Finset.sum_nonneg fun w _ => C0 w, fun n μ ν pμ pν h w hw => ?_⟩
  have var0 : 0 ≤ variation (LostLabels.renamings c) n μ ν :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine (hC w n μ ν pμ pν ((Nat.mul_le_mul_left _ hw).trans h)).trans
    (mul_le_mul_of_nonneg_right ?_ var0)
  exact Finset.single_le_sum (f := C) (fun w _ => C0 w) (by simpa using hw)

end LostTypes
