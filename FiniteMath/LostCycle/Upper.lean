module

public import FiniteMath.LostCycle.Peak
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# The group size h·max(4, m) is enough

The product of the peak polynomials of the h types of a mixture has integral zero. So every
mixture with the same reports is carried by these types. The products that leave out one
type give the weights.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostCycle

variable {m : ℕ} [NeZero m]
set_option linter.unusedSectionVars false

theorem orbit_measurable (q : ZMod m → ℝ) : MeasurableSet {p | sameType q p} := by
  have h : {p | sameType q p} = (Set.univ.image fun a : ZMod m => fun i => q (i + a)) := by
    ext p
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, trivial, funext ha⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨a, fun _ => rfl⟩
  rw [h]
  exact (Set.toFinite _).measurableSet

/-- Laws on finitely many types agree on all sets of types when they agree on each type. -/
theorem same_of_orbits {μ ν : Measure (ZMod m → ℝ)} (s : Finset (ZMod m → ℝ))
    (hμ : ∀ᵐ p ∂μ, ∃ q ∈ s, sameType q p) (hν : ∀ᵐ p ∂ν, ∃ q ∈ s, sameType q p)
    (h : ∀ q ∈ s, μ {p | sameType q p} = ν {p | sameType q p}) : sameMixture μ ν := by
  intro A hA inv
  have key : ∀ t ⊆ s, μ (A ∩ {p | ∃ q ∈ t, sameType q p}) =
      ν (A ∩ {p | ∃ q ∈ t, sameType q p}) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      intro ht
      have ht' : t ⊆ s := (Finset.subset_insert a t).trans ht
      by_cases k : (∃ q ∈ t, sameType q a) ∨ a ∉ A
      · have e : A ∩ {p | ∃ q ∈ insert a t, sameType q p} =
            A ∩ {p | ∃ q ∈ t, sameType q p} := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.exists_mem_insert]
          refine and_congr_right fun hp => or_iff_right_of_imp fun hap => ?_
          rcases k with ⟨q, hq, hqa⟩ | k
          · exact ⟨q, hq, sameType_trans hqa hap⟩
          · exact absurd (inv p a (sameType_symm hap) hp) k
        rw [e, ih ht']
      · push Not at k
        have e : A ∩ {p | ∃ q ∈ insert a t, sameType q p} =
            {p | sameType a p} ∪ (A ∩ {p | ∃ q ∈ t, sameType q p}) := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.exists_mem_insert, Set.mem_union]
          constructor
          · rintro ⟨hp, hap | hq⟩
            · exact Or.inl hap
            · exact Or.inr ⟨hp, hq⟩
          · rintro (hap | ⟨hp, hq⟩)
            · exact ⟨inv a p hap k.2, Or.inl hap⟩
            · exact ⟨hp, Or.inr hq⟩
        have d : Disjoint {p | sameType a p} (A ∩ {p | ∃ q ∈ t, sameType q p}) := by
          rw [Set.disjoint_left]
          rintro p hap ⟨_, q, hq, hqp⟩
          exact k.1 q hq (sameType_trans hqp (sameType_symm hap))
        have m : MeasurableSet {p | sameType a p} := orbit_measurable a
        rw [e, measure_union' d m, measure_union' d m, ih ht', h a (ht (Finset.mem_insert_self a t))]
  have full {ρ : Measure (ZMod m → ℝ)} (hρ : ∀ᵐ p ∂ρ, ∃ q ∈ s, sameType q p) :
      ρ (A ∩ {p | ∃ q ∈ s, sameType q p}) = ρ A :=
    measure_inter_conull hρ
  rw [← full hμ, ← full hν, key s (Finset.Subset.refl s)]

/-- Groups of size h·max(4, m) are enough against every other mixture. -/
theorem any_upper {n h : ℕ} (hn : max 4 m * h ≤ n) {μ ν : Measure (ZMod m → ℝ)}
    (hμ : isMixture μ) (hν : isMixture ν) (aμ : atMost h μ)
    (e : ∀ x : Fin n → ZMod m, report μ x = report ν x) : sameMixture μ ν := by
  obtain ⟨s, hs, cs⟩ := aμ
  choose P dP iP pP zP using peak (m := m)
  -- the product of the peak polynomials over a set of types
  let F (t : Finset (ZMod m → ℝ)) : MvPolynomial (ZMod m) ℝ := ∏ q ∈ t, P q
  have vF (t : Finset (ZMod m → ℝ)) (p : ZMod m → ℝ) :
      MvPolynomial.eval p (F t) = ∏ q ∈ t, MvPolynomial.eval p (P q) := by
    simp [F]
  have dF {t : Finset (ZMod m → ℝ)} (ht : t ⊆ s) : (F t).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ hn)
    refine (Finset.sum_le_card_nsmul _ _ (max 4 m) fun q _ => dP q).trans ?_
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ ((Finset.card_le_card ht).trans hs)
  have iF (t : Finset (ZMod m → ℝ)) (p q : ZMod m → ℝ) (k : sameType p q) :
      MvPolynomial.eval p (F t) = MvPolynomial.eval q (F t) := by
    rw [vF, vF]
    exact Finset.prod_congr rfl fun z _ => iP z p q k
  have cν : ∀ᵐ p ∂ν, ∃ q ∈ s, sameType q p := by
    have z : ∫ p, MvPolynomial.eval p (F s) ∂ν = 0 := by
      rw [← polynomials hμ hν e (F s) (dF (Finset.Subset.refl s)) (iF s)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [cs, hμ.2] with p ⟨q, hq, k⟩ hp
      rw [vF]
      exact Finset.prod_eq_zero hq ((zP q p hp).mpr k)
    have pos : 0 ≤ᵐ[ν] fun p => MvPolynomial.eval p (F s) := by
      filter_upwards [hν.2] with p hp
      change 0 ≤ MvPolynomial.eval p (F s)
      rw [vF]
      exact Finset.prod_nonneg fun q _ => pP q p hp
    have := (integral_eq_zero_iff_of_nonneg_ae pos
      (integrable hν (by simp only [MvPolynomial.eval_eq']; fun_prop))).mp z
    filter_upwards [this, hν.2] with p h0 hp
    change MvPolynomial.eval p (F s) = 0 at h0
    rw [vF, Finset.prod_eq_zero_iff] at h0
    obtain ⟨q, hq, k⟩ := h0
    exact ⟨q, hq, (zP q p hp).mp k⟩
  refine same_of_orbits s cs cν fun a ha => ?_
  have := hμ.1
  have := hν.1
  by_cases sa : a ∈ simplex m
  · let r := s.filter fun q => ¬ sameType q a
    have nz : MvPolynomial.eval a (F r) ≠ 0 := by
      rw [vF]
      exact Finset.prod_ne_zero_iff.mpr fun q hq k =>
        (Finset.mem_filter.mp hq).2 ((zP q a sa).mp k)
    have val {ρ : Measure (ZMod m → ℝ)} (hρ : isMixture ρ) (cρ : ∀ᵐ p ∂ρ, ∃ q ∈ s, sameType q p) :
        ∫ p, MvPolynomial.eval p (F r) ∂ρ =
          ρ.real {p | sameType a p} * MvPolynomial.eval a (F r) := by
      have : ∫ p, MvPolynomial.eval p (F r) ∂ρ =
          ∫ p, ({p | sameType a p}.indicator (fun _ => MvPolynomial.eval a (F r))) p ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [cρ, hρ.2] with p ⟨q, hq, hqp⟩ hp
        by_cases k : sameType a p
        · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left k]
          exact (iF r a p k).symm
        · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right k]
          rw [vF]
          refine Finset.prod_eq_zero (i := q) ?_ ((zP q p hp).mpr hqp)
          exact Finset.mem_filter.mpr ⟨hq, fun z => k (sameType_trans (sameType_symm z) hqp)⟩
      rw [this, integral_indicator_const _ (orbit_measurable a), smul_eq_mul]
    have fin := polynomials hμ hν e (F r) (dF (Finset.filter_subset _ _)) (iF r)
    rw [val hμ cs, val hν cν] at fin
    exact (measureReal_eq_measureReal_iff).mp (mul_right_cancel₀ nz fin)
  · -- a vector outside the simplex carries no weight in either mixture
    have none {ρ : Measure (ZMod m → ℝ)} (hρ : isMixture ρ) : ρ {p | sameType a p} = 0 := by
      have sub : {p | sameType a p} ⊆ {p | p ∉ simplex m} :=
        fun p hp hs => sa (simplex_same (sameType_symm hp) hs)
      exact measure_mono_null sub (ae_iff.mp hρ.2)
    rw [none hμ, none hν]

end LostCycle
