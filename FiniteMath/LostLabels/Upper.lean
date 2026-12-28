module

public import FiniteMath.LostLabels.Average
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The group sizes are enough

Products over one block separate types. Their degree is at most the size of the
largest block, which gives both upper bounds.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostLabels

variable {ι κ : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

def block (c : ι → κ) (i : ι) : Finset ι := univ.filter fun j => c j = c i

theorem block_le (c : ι → κ) (i : ι) : (block c i).card ≤ largest c :=
  Finset.le_sup (f := fun i => (univ.filter fun j => c j = c i).card) (Finset.mem_univ i)

/-- The product of (u + p j) over the block of slot i. -/
def factor (c : ι → κ) (i : ι) (u : ℝ) : MvPolynomial ι ℝ :=
  ∏ j ∈ block c i, (MvPolynomial.C u + MvPolynomial.X j)

theorem eval_factor (c : ι → κ) (i : ι) (u : ℝ) (p : ι → ℝ) :
    MvPolynomial.eval p (factor c i u) = ∏ j ∈ block c i, (u + p j) := by
  simp [factor]

theorem degree_factor (c : ι → κ) (i : ι) (u : ℝ) : (factor c i u).totalDegree ≤ largest c := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ (block_le c i))
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  simp

theorem factor_same (c : ι → κ) (i : ι) (u : ℝ) {p q : ι → ℝ} (h : sameType c p q) :
    MvPolynomial.eval p (factor c i u) = MvPolynomial.eval q (factor c i u) := by
  obtain ⟨σ, hc, hp⟩ := h
  rw [eval_factor, eval_factor]
  symm
  refine Finset.prod_equiv σ ?_ ?_
  · intro j
    simp [block, hc]
  · intro j _
    rw [hp]

/-- Equal numbers of slots with each block and value give a renaming inside blocks. -/
theorem same_of_card (c : ι → κ) (p q : ι → ℝ)
    (h : ∀ i v, ((block c i).filter fun j => p j = v).card = ((block c i).filter fun j => q j = v).card) :
    sameType c p q := by
  have e (z : κ × ℝ) : {j // (c j, q j) = z} ≃ {j // (c j, p j) = z} := by
    apply Fintype.equivOfCardEq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hz : ∃ i, c i = z.1
    · obtain ⟨i, hi⟩ := hz
      have := h i z.2
      simp only [block, Finset.filter_filter, hi] at this
      simpa only [Prod.ext_iff] using this.symm
    · have a (f : ι → ℝ) : (univ.filter fun j => (c j, f j) = z) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun j _ hj => hz ⟨j, ?_⟩
        rw [← hj]
      rw [a, a]
  have k := Equiv.ofFiberEquiv_map e
  exact ⟨Equiv.ofFiberEquiv e, fun i => congrArg Prod.fst (k i), fun i => congrArg Prod.snd (k i)⟩

/-- Lemma 2 of the note: the products over blocks at b points determine the type. -/
theorem same_of_factors (c : ι → κ) (p q : ι → ℝ)
    (h : ∀ i, ∀ u ∈ range (largest c),
      MvPolynomial.eval p (factor c i u) = MvPolynomial.eval q (factor c i u)) :
    sameType c p q := by
  apply same_of_card
  intro i v
  have monic (f : ι → ℝ) : (∏ j ∈ block c i, (Polynomial.X - Polynomial.C (-f j))).Monic :=
    Polynomial.monic_prod_X_sub_C _ _
  have deg (f : ι → ℝ) :
      (∏ j ∈ block c i, (Polynomial.X - Polynomial.C (-f j))).degree = ((block c i).card : WithBot ℕ) := by
    rw [Polynomial.degree_prod]
    simp
  have e : ∏ j ∈ block c i, (Polynomial.X - Polynomial.C (-p j)) =
      ∏ j ∈ block c i, (Polynomial.X - Polynomial.C (-q j)) := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (range (largest c))
      (v := fun u : ℕ => (u : ℝ)) (Nat.cast_injective.injOn) ?_ ?_
    · refine (Polynomial.degree_sub_lt_left ((deg p).trans (deg q).symm) (monic p).ne_zero
        ((monic p).leadingCoeff.trans (monic q).leadingCoeff.symm)).trans_le ?_
      rw [deg p, Finset.card_range]
      exact_mod_cast block_le c i
    · intro u hu
      have := h i u hu
      rw [eval_factor, eval_factor] at this
      simpa [Polynomial.eval_prod] using this
  have r (f : ι → ℝ) : (∏ j ∈ block c i, (Polynomial.X - Polynomial.C (-f j))).roots.count (-v) =
      ((block c i).filter fun j => f j = v).card := by
    have e1 : (∏ j ∈ block c i, (Polynomial.X - Polynomial.C (-f j))).roots =
        (block c i).val.map fun j => -f j := by
      rw [← Polynomial.roots_multiset_prod_X_sub_C ((block c i).val.map fun j => -f j),
        Multiset.map_map]
      rfl
    rw [e1, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    refine Multiset.filter_congr fun j _ => ?_
    rw [neg_inj, eq_comm]
  rw [← r p, ← r q, e]

theorem factor_differs {c : ι → κ} {p q : ι → ℝ} (h : ¬ sameType c p q) :
    ∃ i, ∃ u : ℝ, MvPolynomial.eval p (factor c i u) ≠ MvPolynomial.eval q (factor c i u) := by
  by_contra! k
  exact h (same_of_factors c p q fun i u _ => k i u)

theorem orbit_measurable (c : ι → κ) (q : ι → ℝ) : MeasurableSet {p | sameType c q p} := by
  have h : {p | sameType c q p} = (Set.univ.image fun σ : renamings c => fun i => q (σ.1 i)) := by
    ext p
    constructor
    · rintro ⟨σ, hc, hp⟩
      exact ⟨⟨σ, hc⟩, trivial, funext hp⟩
    · rintro ⟨σ, _, rfl⟩
      exact ⟨σ.1, σ.2, fun _ => rfl⟩
  rw [h]
  exact (Set.toFinite _).measurableSet

/-- Laws on finitely many types agree on all sets of types when they agree on each type. -/
theorem same_of_orbits {c : ι → κ} {μ ν : Measure (ι → ℝ)} (s : Finset (ι → ℝ))
    (hμ : ∀ᵐ p ∂μ, ∃ q ∈ s, sameType c q p) (hν : ∀ᵐ p ∂ν, ∃ q ∈ s, sameType c q p)
    (h : ∀ q ∈ s, μ {p | sameType c q p} = ν {p | sameType c q p}) : sameMixture c μ ν := by
  intro A hA inv
  have key : ∀ t ⊆ s, μ (A ∩ {p | ∃ q ∈ t, sameType c q p}) =
      ν (A ∩ {p | ∃ q ∈ t, sameType c q p}) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      intro ht
      have ht' : t ⊆ s := (Finset.subset_insert a t).trans ht
      by_cases k : (∃ q ∈ t, sameType c q a) ∨ a ∉ A
      · have e : A ∩ {p | ∃ q ∈ insert a t, sameType c q p} =
            A ∩ {p | ∃ q ∈ t, sameType c q p} := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.exists_mem_insert]
          refine and_congr_right fun hp => or_iff_right_of_imp fun hap => ?_
          rcases k with ⟨q, hq, hqa⟩ | k
          · exact ⟨q, hq, sameType_trans hqa hap⟩
          · exact absurd (inv p a (sameType_symm hap) hp) k
        rw [e, ih ht']
      · push Not at k
        have e : A ∩ {p | ∃ q ∈ insert a t, sameType c q p} =
            {p | sameType c a p} ∪ (A ∩ {p | ∃ q ∈ t, sameType c q p}) := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.exists_mem_insert, Set.mem_union]
          constructor
          · rintro ⟨hp, hap | hq⟩
            · exact Or.inl hap
            · exact Or.inr ⟨hp, hq⟩
          · rintro (hap | ⟨hp, hq⟩)
            · exact ⟨inv a p hap k.2, Or.inl hap⟩
            · exact ⟨hp, Or.inr hq⟩
        have d : Disjoint {p | sameType c a p} (A ∩ {p | ∃ q ∈ t, sameType c q p}) := by
          rw [Set.disjoint_left]
          rintro p hap ⟨_, q, hq, hqp⟩
          exact k.1 q hq (sameType_trans hqp (sameType_symm hap))
        have m : MeasurableSet {p | sameType c a p} := orbit_measurable c a
        rw [e, measure_union' d m, measure_union' d m, ih ht', h a (ht (Finset.mem_insert_self a t))]
  have full {ρ : Measure (ι → ℝ)} (hρ : ∀ᵐ p ∂ρ, ∃ q ∈ s, sameType c q p) :
      ρ (A ∩ {p | ∃ q ∈ s, sameType c q p}) = ρ A :=
    measure_inter_conull hρ
  rw [← full hμ, ← full hν, key s (Finset.Subset.refl s)]

/-- Groups of size b(2h−1) are enough for two mixtures with at most h types. -/
theorem bounded_upper {c : ι → κ} {n h : ℕ} (hh : 0 < h) (hn : largest c * (2*h-1) ≤ n)
    {μ ν : Measure (ι → ℝ)} (hμ : isMixture μ) (hν : isMixture ν)
    (aμ : atMost c h μ) (aν : atMost c h ν)
    (e : ∀ x : Fin n → ι, report c μ x = report c ν x) : sameMixture c μ ν := by
  obtain ⟨s, hs, cs⟩ := aμ
  obtain ⟨t, ht, ct⟩ := aν
  refine same_of_orbits (s ∪ t)
    (cs.mono fun p ⟨q, hq, h⟩ => ⟨q, Finset.mem_union_left _ hq, h⟩)
    (ct.mono fun p ⟨q, hq, h⟩ => ⟨q, Finset.mem_union_right _ hq, h⟩) ?_
  intro a ha
  let r := (s ∪ t).filter fun q => ¬ sameType c q a
  have hr : r.card ≤ 2*h-1 := by
    have : r ⊆ (s ∪ t).erase a := fun q hq =>
      Finset.mem_erase.mpr ⟨fun k => (Finset.mem_filter.mp hq).2 (k ▸ sameType_refl c a),
        (Finset.mem_filter.mp hq).1⟩
    have h1 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem ha] at h1
    have h2 := Finset.card_union_le s t
    omega
  have ex (q : ι → ℝ) : ∃ i, ∃ u : ℝ, ¬ sameType c q a →
      MvPolynomial.eval q (factor c i u) ≠ MvPolynomial.eval a (factor c i u) := by
    by_cases k : sameType c q a
    · have : Nonempty ι := by
        by_contra hι
        rw [not_nonempty_iff] at hι
        have : simplex ι = ∅ := by
          ext p
          simp [simplex]
        have z := hμ.2
        rw [this] at z
        have := hμ.1
        simp only [Set.mem_empty_iff_false, Filter.eventually_false_iff_eq_bot, ae_eq_bot] at z
        exact (IsProbabilityMeasure.ne_zero μ z).elim
      exact ⟨Classical.arbitrary ι, 0, fun h => absurd k h⟩
    · obtain ⟨i, u, hu⟩ := factor_differs k
      exact ⟨i, u, fun _ => hu⟩
  choose i u hu using ex
  let P : MvPolynomial ι ℝ := ∏ q ∈ r,
    (factor c (i q) (u q) - MvPolynomial.C (MvPolynomial.eval q (factor c (i q) (u q))))
  have dP : P.totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ hn)
    refine (Finset.sum_le_card_nsmul _ _ (largest c) fun q _ =>
      (MvPolynomial.totalDegree_sub_C_le _ _).trans (degree_factor c _ _)).trans ?_
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ hr
  have vP (p : ι → ℝ) : MvPolynomial.eval p P = ∏ q ∈ r,
      (MvPolynomial.eval p (factor c (i q) (u q)) - MvPolynomial.eval q (factor c (i q) (u q))) := by
    simp [P]
  have iP (p q : ι → ℝ) (h : sameType c p q) : MvPolynomial.eval p P = MvPolynomial.eval q P := by
    rw [vP, vP]
    exact Finset.prod_congr rfl fun z _ => by rw [factor_same c _ _ h]
  have nz : MvPolynomial.eval a P ≠ 0 := by
    rw [vP]
    exact Finset.prod_ne_zero_iff.mpr fun q hq =>
      sub_ne_zero.mpr (hu q (Finset.mem_filter.mp hq).2).symm
  have val {ρ : Measure (ι → ℝ)} (hρ : isMixture ρ)
      (cρ : ∀ᵐ p ∂ρ, ∃ q ∈ s ∪ t, sameType c q p) :
      ∫ p, MvPolynomial.eval p P ∂ρ = ρ.real {p | sameType c a p} * MvPolynomial.eval a P := by
    have : ∫ p, MvPolynomial.eval p P ∂ρ =
        ∫ p, ({p | sameType c a p}.indicator (fun _ => MvPolynomial.eval a P)) p ∂ρ := by
      refine integral_congr_ae (cρ.mono fun p ⟨q, hq, hqp⟩ => ?_)
      by_cases k : sameType c a p
      · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left k]
        exact (iP a p k).symm
      · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right k]
        rw [vP]
        refine Finset.prod_eq_zero (i := q) ?_ ?_
        · exact Finset.mem_filter.mpr ⟨hq, fun z => k (sameType_trans (sameType_symm z) hqp)⟩
        · rw [factor_same c _ _ hqp, sub_self]
    rw [this, integral_indicator_const _ (orbit_measurable c a), smul_eq_mul]
  have fin := polynomials hμ hν e P dP iP
  rw [val hμ (cs.mono fun p ⟨q, hq, h⟩ => ⟨q, Finset.mem_union_left _ hq, h⟩),
    val hν (ct.mono fun p ⟨q, hq, h⟩ => ⟨q, Finset.mem_union_right _ hq, h⟩)] at fin
  have := hμ.1
  have := hν.1
  exact (measureReal_eq_measureReal_iff).mp (mul_right_cancel₀ nz fin)

/-- Groups of size 2bh are enough against every other mixture. -/
theorem any_upper {c : ι → κ} {n h : ℕ} (hh : 0 < h) (hn : largest c * (2*h) ≤ n)
    {μ ν : Measure (ι → ℝ)} (hμ : isMixture μ) (hν : isMixture ν) (aμ : atMost c h μ)
    (e : ∀ x : Fin n → ι, report c μ x = report c ν x) : sameMixture c μ ν := by
  have aμ' := aμ
  obtain ⟨s, hs, cs⟩ := aμ
  let D (q : ι → ℝ) : MvPolynomial ι ℝ := ∑ i, ∑ u ∈ range (largest c),
    (factor c i u - MvPolynomial.C (MvPolynomial.eval q (factor c i u)))^2
  let F := ∏ q ∈ s, D q
  have vD (q p : ι → ℝ) : MvPolynomial.eval p (D q) = ∑ i, ∑ u ∈ range (largest c),
      (MvPolynomial.eval p (factor c i u) - MvPolynomial.eval q (factor c i u))^2 := by
    simp [D]
  have pD (q p : ι → ℝ) : 0 ≤ MvPolynomial.eval p (D q) := by
    rw [vD]
    positivity
  have zD (q p : ι → ℝ) : MvPolynomial.eval p (D q) = 0 ↔ sameType c q p := by
    rw [vD]
    constructor
    · intro z
      refine same_of_factors c q p fun i u hu => ?_
      have z1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp z i (Finset.mem_univ i)
      have z2 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by positivity)).mp z1 u hu
      exact (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp z2)).symm
    · intro k
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => ?_
      rw [factor_same c i u k, sub_self, zero_pow two_ne_zero]
  have dF : F.totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ hn)
    refine (Finset.sum_le_card_nsmul _ _ (2 * largest c) fun q _ => ?_).trans ?_
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
      refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 ?_)
      exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (degree_factor c _ _)
    · rw [smul_eq_mul]
      nlinarith [Nat.zero_le (largest c)]
  have vF (p : ι → ℝ) : MvPolynomial.eval p F = ∏ q ∈ s, MvPolynomial.eval p (D q) := by
    simp [F]
  have iF (p q : ι → ℝ) (k : sameType c p q) : MvPolynomial.eval p F = MvPolynomial.eval q F := by
    rw [vF, vF]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [vD, vD]
    simp only [factor_same c _ _ k]
  have z : ∫ p, MvPolynomial.eval p F ∂ν = 0 := by
    rw [← polynomials hμ hν e F dF iF]
    refine integral_eq_zero_of_ae (cs.mono fun p ⟨q, hq, k⟩ => ?_)
    change MvPolynomial.eval p F = 0
    rw [vF]
    exact Finset.prod_eq_zero hq ((zD q p).mpr k)
  have pF (p : ι → ℝ) : 0 ≤ MvPolynomial.eval p F := by
    rw [vF]
    exact Finset.prod_nonneg fun q _ => pD q p
  have aν : atMost c h ν := by
    refine ⟨s, hs, ?_⟩
    have := (integral_eq_zero_iff_of_nonneg pF
      (integrable hν (by simp only [MvPolynomial.eval_eq']; fun_prop))).mp z
    refine this.mono fun p hp => ?_
    have hp' : MvPolynomial.eval p F = 0 := hp
    rw [vF, Finset.prod_eq_zero_iff] at hp'
    obtain ⟨q, hq, k⟩ := hp'
    exact ⟨q, hq, (zD q p).mp k⟩
  exact bounded_upper hh ((Nat.mul_le_mul_left _ (by omega)).trans hn) hμ hν aμ' aν e

end LostLabels
