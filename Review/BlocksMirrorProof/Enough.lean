module

public import Review.BlocksMirrorProof.Span
public import FiniteMath.LostPrinciple.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The sizes are enough for a finite reflection group -/

noncomputable section
open Finset MeasureTheory
open scoped Classical InnerProductSpace
namespace ChangingBlocks
namespace Mirrors

variable {d : ℕ}

/-! ## Polynomials that are constant in the direction a -/

theorem mirror_along {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ k : ℝ, mirror a y = y + k • a := by
  refine ⟨-(2 * ⟪‖a‖⁻¹ • a, y⟫_ℝ) * ‖a‖⁻¹, ?_⟩
  rw [← mirror_unit a ha, mirror_apply (unit_norm ha), smul_smul, sub_eq_add_neg, neg_mul,
    neg_smul]

/-- The polynomial ⟪v, y⟫ - c. -/
def lin (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i - MvPolynomial.C c

theorem val_lin (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) (y) : val (lin v c) y = ⟪v, y⟫_ℝ - c := by
  unfold val lin
  simp [PiLp.inner_apply, mul_comm]

theorem lin_degree (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) : (lin v c).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X j).le

theorem exists_lin {a y z : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (off : ¬ ∃ k : ℝ, y = z + k • a) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ 1 ∧ (∀ x (k : ℝ), val P (x + k • a) = val P x) ∧
      val P z = 0 ∧ val P y ≠ 0 := by
  have aa : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr ha
  set c := ⟪a, y - z⟫_ℝ / ⟪a, a⟫_ℝ with hc
  set v := (y - z) - c • a with hv
  have va : ⟪v, a⟫_ℝ = 0 := by
    rw [hv, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hc,
      div_mul_cancel₀ _ aa, sub_self]
  have v0 : v ≠ 0 := fun e => off ⟨c, by rw [← sub_eq_zero.mp e]; abel⟩
  refine ⟨lin v ⟪v, z⟫_ℝ, lin_degree _ _, fun x k => ?_, ?_, ?_⟩
  · rw [val_lin, val_lin, inner_add_right, inner_smul_right, va, mul_zero, add_zero]
  · rw [val_lin, sub_self]
  · rw [val_lin, ← inner_sub_right]
    have : y - z = v + c • a := by rw [hv]; abel
    rw [this, inner_add_right, inner_smul_right, va, mul_zero, add_zero]
    exact inner_self_ne_zero.mpr v0

theorem exists_square {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (q : EuclideanSpace ℝ (Fin d)) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ 2 ∧ (∀ x (k : ℝ), val P (x + k • a) = val P x) ∧
      (∀ x, 0 ≤ val P x) ∧ ∀ x, val P x = 0 ↔ ∃ k : ℝ, x = q + k • a := by
  have aa : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.mpr ha
  let e : Fin d → MvPolynomial (Fin d) ℝ := fun i => lin (EuclideanSpace.single i 1) (q i)
  let P := MvPolynomial.C ⟪a, a⟫_ℝ * ∑ i, e i ^ 2 + MvPolynomial.C (-1) * lin a ⟪a, q⟫_ℝ ^ 2
  have vP : ∀ x, val P x = ⟪a, a⟫_ℝ * ⟪x - q, x - q⟫_ℝ - ⟪a, x - q⟫_ℝ ^ 2 := by
    intro x
    have h1 : ∀ i, MvPolynomial.eval (fun i => x i) (e i) = x i - q i := fun i => by
      have := val_lin (EuclideanSpace.single i 1) (q i) x
      rw [EuclideanSpace.inner_single_left] at this
      simpa [val] using this
    have h2 : MvPolynomial.eval (fun i => x i) (lin a ⟪a, q⟫_ℝ) = ⟪a, x - q⟫_ℝ := by
      rw [inner_sub_right]; exact val_lin a ⟪a, q⟫_ℝ x
    have h3 : ⟪x - q, x - q⟫_ℝ = ∑ i, (x i - q i) ^ 2 := by
      rw [PiLp.inner_apply]
      simp [sq]
    unfold val
    simp only [P, map_add, map_mul, map_sum, map_pow, MvPolynomial.eval_C, h1, h2, h3]
    ring
  have key : ∀ x, ⟪a, a⟫_ℝ * val P x =
      ⟪⟪a, a⟫_ℝ • (x - q) - ⟪a, x - q⟫_ℝ • a, ⟪a, a⟫_ℝ • (x - q) - ⟪a, x - q⟫_ℝ • a⟫_ℝ := by
    intro x
    rw [vP]
    generalize x - q = u
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm a u]
    ring
  refine ⟨P, ?_, fun x k => ?_, fun x => ?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (lin_degree _ _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (lin_degree _ _))
  · rw [vP, vP]
    have : x + k • a - q = (x - q) + k • a := by abel
    rw [this]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm a (x - q)]
    ring
  · have := key x
    have p : 0 ≤ ⟪a, a⟫_ℝ * val P x := by rw [this]; exact real_inner_self_nonneg
    exact nonneg_of_mul_nonneg_right p aa
  · have := key x
    rw [h, mul_zero] at this
    have := sub_eq_zero.mp (inner_self_eq_zero.mp this.symm)
    refine ⟨⟪a, x - q⟫_ℝ / ⟪a, a⟫_ℝ, ?_⟩
    have e : x - q = (⟪a, x - q⟫_ℝ / ⟪a, a⟫_ℝ) • a := by
      rw [div_eq_inv_mul, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ aa.ne', one_smul]
    rw [← e]; abel
  · rintro ⟨k, rfl⟩
    rw [vP, add_sub_cancel_left]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring

/-- Products of polynomials that are constant in the direction a. -/
theorem exists_prod {a : EuclideanSpace ℝ (Fin d)} {T : Type*} (Z : Finset T) (e : ℕ)
    (f : T → MvPolynomial (Fin d) ℝ) (deg : ∀ z ∈ Z, (f z).totalDegree ≤ e)
    (free : ∀ z ∈ Z, ∀ x (k : ℝ), val (f z) (x + k • a) = val (f z) x) :
    (∏ z ∈ Z, f z).totalDegree ≤ Z.card * e ∧
    (∀ x (k : ℝ), val (∏ z ∈ Z, f z) (x + k • a) = val (∏ z ∈ Z, f z) x) ∧
    ∀ x, val (∏ z ∈ Z, f z) x = ∏ z ∈ Z, val (f z) x := by
  have v : ∀ x, val (∏ z ∈ Z, f z) x = ∏ z ∈ Z, val (f z) x := fun x => by
    unfold val; rw [map_prod]
  refine ⟨?_, fun x k => ?_, v⟩
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ e deg).trans (by rw [smul_eq_mul])
  · rw [v, v]
    exact Finset.prod_congr rfl fun z hz => free z hz x k

/-! ## Integrals -/

variable {K : Set (EuclideanSpace ℝ (Fin d))}

theorem val_continuous (P : MvPolynomial (Fin d) ℝ) : Continuous (val P) := by
  unfold val
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; fun_prop
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (by fun_prop)

/-- The polynomial as a continuous function on K. -/
def onK (P : MvPolynomial (Fin d) ℝ) : C(K, ℝ) :=
  ⟨fun p => val P p, (val_continuous P).comp continuous_subtypeVal⟩

theorem val_integrable (compact : IsCompact K) (P : MvPolynomial (Fin d) ℝ) (μ : Measure K)
    [IsFiniteMeasure μ] : Integrable (fun p : K => val P p) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  exact LostPrinciple.integrable (onK P) μ

/-- The difference of the integrals. -/
def gapOf (compact : IsCompact K) (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun P := ∫ p : K, val P p ∂μ - ∫ p : K, val P p ∂ν
  map_add' P Q := by
    simp only [val_add]
    rw [integral_add (val_integrable compact P μ) (val_integrable compact Q μ),
      integral_add (val_integrable compact P ν) (val_integrable compact Q ν)]
    ring
  map_smul' c P := by
    have : ∀ y, val (c • P) y = c * val P y := fun y => by simp [val, MvPolynomial.smul_eval]
    simp only [this]
    rw [integral_const_mul, integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_sub]

/-- The points where the masses differ. -/
def differing (μ ν : Measure K) (Z : Finset K) : Finset K :=
  Z.filter fun z => μ.real {z} ≠ ν.real {z}

/-- The points of the two laws where the masses differ, as points of the space. -/
theorem alone_zero (compact : IsCompact K) {μ ν : Measure K} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {Z : Finset K} (cμ : ∀ᵐ p ∂μ, p ∈ Z) (cν : ∀ᵐ p ∂ν, p ∈ Z)
    {P : MvPolynomial (Fin d) ℝ} (e : ∫ p : K, val P p ∂μ = ∫ p : K, val P p ∂ν) {y : K}
    (hy : y ∈ differing μ ν Z) (zero : ∀ z ∈ differing μ ν Z, z ≠ y → val P z = 0) :
    val P y = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have h1 := LostPrinciple.integral_atoms cμ (onK P)
  have h2 := LostPrinciple.integral_atoms cν (onK P)
  change ∫ p : K, val P p ∂μ = ∑ x ∈ Z, μ.real {x} * val P x at h1
  change ∫ p : K, val P p ∂ν = ∑ x ∈ Z, ν.real {x} * val P x at h2
  rw [h1, h2, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem y (Finset.mem_filter.mp hy).1, ← sub_mul, mul_eq_zero] at e
  · exact e.resolve_left (sub_ne_zero.mpr (Finset.mem_filter.mp hy).2)
  · intro z hz ne
    rw [← sub_mul]
    by_cases k : μ.real {z} = ν.real {z}
    · rw [k, sub_self, zero_mul]
    · rw [zero z (Finset.mem_filter.mpr ⟨hz, k⟩) ne, mul_zero]

theorem differing_nonempty {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Z : Finset K} (cμ : ∀ᵐ p ∂μ, p ∈ Z) (cν : ∀ᵐ p ∂ν, p ∈ Z) (ne : μ ≠ ν) :
    (differing μ ν Z).Nonempty := by
  by_contra k
  rw [Finset.not_nonempty_iff_eq_empty] at k
  refine ne (LostPrinciple.eq_of_atoms cμ cν fun z hz => ?_)
  by_contra h
  exact Finset.notMem_empty z (k ▸ Finset.mem_filter.mpr ⟨hz, h⟩)

/-- Both laws integrate the polynomials of degree at most n that are constant along a to the
same value. -/
def agreeAlong (n : ℕ) (a : EuclideanSpace ℝ (Fin d)) (μ ν : Measure K) : Prop :=
  ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n → (∀ x (k : ℝ), val P (x + k • a) = val P x) →
    ∫ p : K, val P p ∂μ = ∫ p : K, val P p ∂ν

/-- A vector whose reflection lies in W. -/
abbrev isRoot (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) : Prop := a ≠ 0 ∧ mirror a ∈ W

theorem mixtures_enough (compact : IsCompact K)
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))} {h n N : ℕ}
    (card : ∀ Z P : Finset (EuclideanSpace ℝ (Fin d)), Z.Nonempty → P ⊆ Z →
      (∀ a, a ≠ 0 → mirror a ∈ W → ∀ z ∈ Z,
        (∃ y ∈ Z, y ≠ z ∧ ∃ k : ℝ, y = z + k • a) ∧ ∃ p ∈ P, ∃ k : ℝ, p = z + k • a) →
      N ≤ Z.card ∧ N ≤ 2 * P.card)
    (hN : 2 * h < N) (hn : 2 * h - 1 ≤ n) {μ ν : Measure K} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (aμ : LostPrinciple.atMost h μ) (aν : LostPrinciple.atMost h ν)
    (e : ∀ a, isRoot W a → agreeAlong n a μ ν) : μ = ν := by
  obtain ⟨s, hs, cs⟩ := aμ
  obtain ⟨t, ht, ct⟩ := aν
  by_contra ne
  have cμ : ∀ᵐ p ∂μ, p ∈ s ∪ t := cs.mono fun p hp => Finset.mem_union_left _ hp
  have cν : ∀ᵐ p ∂ν, p ∈ s ∪ t := ct.mono fun p hp => Finset.mem_union_right _ hp
  set Z := differing μ ν (s ∪ t) with hZ
  have small : Z.card ≤ 2 * h := by
    have h1 : Z.card ≤ (s ∪ t).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := Finset.card_union_le s t
    omega
  have np : ¬ ∀ a, isRoot W a → ∀ z ∈ Z, ∃ y ∈ Z, y ≠ z ∧ ∃ k : ℝ, (y : EuclideanSpace ℝ (Fin d)) =
      z + k • a := by
    intro good
    have := (card (Z.image Subtype.val) (Z.image Subtype.val)
      ((differing_nonempty cμ cν ne).image _) subset_rfl fun a ha hm z hz => by
        obtain ⟨z, hz', rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨y, hy, nyz, k⟩ := good a ⟨ha, hm⟩ z hz'
        exact ⟨⟨y, Finset.mem_image_of_mem _ hy, fun c => nyz (Subtype.ext c), k⟩, z, hz, 0, by simp⟩).1
    have := this.trans Finset.card_image_le
    omega
  push Not at np
  obtain ⟨a, ra, y, hy, alone⟩ := np
  have ex : ∀ z : K, ∃ P : MvPolynomial (Fin d) ℝ, z ∈ Z.erase y → P.totalDegree ≤ 1 ∧
      (∀ x (k : ℝ), val P (x + k • a) = val P x) ∧ val P z = 0 ∧ val P y ≠ 0 := by
    intro z
    by_cases hz : z ∈ Z.erase y
    · obtain ⟨ne, hz⟩ := Finset.mem_erase.mp hz
      have := alone z hz ne
      obtain ⟨P, hP⟩ := exists_lin (y := (y : EuclideanSpace ℝ (Fin d))) (z := z) ra.1 fun ⟨k, hk⟩ =>
        this (-k) (by rw [hk, neg_smul]; abel)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun k => absurd k hz⟩
  choose f hf using ex
  obtain ⟨p1, p2, p3⟩ := exists_prod (a := a) (Z.erase y) 1 f (fun z hz => (hf z hz).1)
    fun z hz => (hf z hz).2.1
  have z := alone_zero compact cμ cν (e a ra _ (by
      rw [Finset.card_erase_of_mem hy] at p1
      omega) p2) hy fun z hz k => by
    rw [p3]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨k, hz⟩) (hf z (Finset.mem_erase.mpr ⟨k, hz⟩)).2.2.1
  rw [p3, Finset.prod_eq_zero_iff] at z
  obtain ⟨q, hq, k⟩ := z
  exact (hf q hq).2.2.2 k

/-- Outside the points P where μ has more mass, the other law is carried by points on lines
through P in direction a. -/
theorem near_along (compact : IsCompact K) {n : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0)
    {μ ν : Measure K} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : agreeAlong n a μ ν)
    {s : Finset K} (cs : ∀ᵐ p ∂μ, p ∈ s) (hn : 2 * s.card ≤ n) :
    (∀ᵐ p ∂ν, p ∈ s ∨ ∃ q ∈ s.filter fun z => ν.real {z} < μ.real {z}, ∃ k : ℝ,
      (p : EuclideanSpace ℝ (Fin d)) = q + k • a) ∧
    ∀ p : K, μ.real {p} < ν.real {p} → ∃ q ∈ s.filter fun z => ν.real {z} < μ.real {z},
      ∃ k : ℝ, (p : EuclideanSpace ℝ (Fin d)) = q + k • a := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  set T := s.filter fun z => ν.real {z} < μ.real {z} with hT
  choose f f1 f2 f3 f4 using exists_square ha
  obtain ⟨p1, p2, p3⟩ := exists_prod (a := a) T 2 (fun q : K => f q) (fun q _ => f1 q)
    fun q _ => f2 q
  set Q := ∏ q ∈ T, f (q : EuclideanSpace ℝ (Fin d)) with hQ
  have nn : ∀ x, 0 ≤ val Q x := fun x => by rw [p3]; exact Finset.prod_nonneg fun q _ => f3 q x
  have zero : ∀ x, val Q x = 0 ↔ ∃ q ∈ T, ∃ k : ℝ, x = q + k • a := fun x => by
    rw [p3, Finset.prod_eq_zero_iff]
    exact exists_congr fun q => and_congr_right fun _ => f4 q x
  have cT : T.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have eq := e Q (by omega) p2
  have ms : MeasurableSet (s : Set K) := s.measurableSet
  have i1 := LostPrinciple.integral_atoms cs (onK Q)
  change ∫ p : K, val Q p ∂μ = ∑ x ∈ s, μ.real {x} * val Q x at i1
  have i2 : ∫ p in (s : Set K), val Q p ∂ν = ∑ x ∈ s, ν.real {x} * val Q x := by
    rw [setIntegral_finset _ (val_integrable compact Q ν).integrableOn]
    rfl
  rw [i1, ← integral_add_compl ms (val_integrable compact Q ν), i2] at eq
  have rest : 0 ≤ ∫ p in (s : Set K)ᶜ, val Q p ∂ν := integral_nonneg fun p => nn p
  have term (z : K) (hz : z ∈ s) : 0 ≤ (ν.real {z} - μ.real {z}) * val Q z := by
    by_cases k : ν.real {z} < μ.real {z}
    · rw [(zero z).mpr ⟨z, Finset.mem_filter.mpr ⟨hz, k⟩, 0, by simp⟩, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (not_lt.mp k)) (nn z)
  have total : ∑ z ∈ s, (ν.real {z} - μ.real {z}) * val Q z + ∫ p in (s : Set K)ᶜ, val Q p ∂ν = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have pos := Finset.sum_nonneg term
  have first : ∀ᵐ p ∂ν, p ∈ s ∨ ∃ q ∈ T, ∃ k : ℝ, (p : EuclideanSpace ℝ (Fin d)) = q + k • a := by
    have z : ∫ p in (s : Set K)ᶜ, val Q p ∂ν = 0 := by linarith
    have := (integral_eq_zero_iff_of_nonneg (fun p : K => nn p)
      (val_integrable compact Q ν).integrableOn).mp z
    rw [Filter.EventuallyEq, ae_restrict_iff' ms.compl] at this
    refine this.mono fun p hp => ?_
    by_cases k : p ∈ s
    · exact Or.inl k
    · exact Or.inr ((zero p).mp (hp k))
  refine ⟨first, fun p k => ?_⟩
  by_cases hp : p ∈ s
  · have z := (Finset.sum_eq_zero_iff_of_nonneg term).mp (by linarith) p hp
    exact (zero p).mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr k).ne')
  · by_contra no
    have : ν {p} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr (by
      intro c; exact (not_or.mpr ⟨hp, no⟩) c)) (ae_iff.mp first)
    rw [Measure.real, Measure.real, this] at k
    exact absurd k (not_lt.mpr ENNReal.toReal_nonneg)

/-- Points on lines in two directions through finitely many points are finite in number. -/
theorem finite_cross {a b : EuclideanSpace ℝ (Fin d)} (off : ¬ ∃ k : ℝ, a = k • b)
    (T : Finset K) : {z : K | (∃ q ∈ T, ∃ k : ℝ, (z : EuclideanSpace ℝ (Fin d)) = q + k • a) ∧
      ∃ q ∈ T, ∃ k : ℝ, (z : EuclideanSpace ℝ (Fin d)) = q + k • b}.Finite := by
  choose! f hf using fun z : K => fun h : (∃ q ∈ T, ∃ k : ℝ, (z : EuclideanSpace ℝ (Fin d)) = q + k • a) => h
  choose! g hg using fun z : K => fun h : (∃ q ∈ T, ∃ k : ℝ, (z : EuclideanSpace ℝ (Fin d)) = q + k • b) => h
  refine Set.Finite.of_finite_image (f := fun z => (f z, g z))
    ((T ×ˢ T).finite_toSet.subset ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨(hf z hz.1).1, (hg z hz.2).1⟩)
  · intro y hy z hz e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨-, k1, h1⟩ := hf y hy.1
    obtain ⟨-, k2, h2⟩ := hf z hz.1
    obtain ⟨-, k3, h3⟩ := hg y hy.2
    obtain ⟨-, k4, h4⟩ := hg z hz.2
    rw [e1] at h1
    rw [e2] at h3
    have A : (k1 - k2) • a = (k3 - k4) • b := by
      have : (y : EuclideanSpace ℝ (Fin d)) - z = (k1 - k2) • a := by rw [h1, h2, sub_smul]; abel
      rw [← this, h3, h4, sub_smul]; abel
    have : k1 = k2 := by
      by_contra ne
      refine off ⟨(k1 - k2)⁻¹ * (k3 - k4), ?_⟩
      rw [← smul_smul, ← A, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ne), one_smul]
    exact Subtype.ext (by rw [h1, h2, this])

theorem laws_enough (compact : IsCompact K)
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))} {h n N : ℕ}
    (card : ∀ Z P : Finset (EuclideanSpace ℝ (Fin d)), Z.Nonempty → P ⊆ Z →
      (∀ a, a ≠ 0 → mirror a ∈ W → ∀ z ∈ Z,
        (∃ y ∈ Z, y ≠ z ∧ ∃ k : ℝ, y = z + k • a) ∧ ∃ p ∈ P, ∃ k : ℝ, p = z + k • a) →
      N ≤ Z.card ∧ N ≤ 2 * P.card)
    (two : ∃ a b, isRoot W a ∧ isRoot W b ∧ ¬ ∃ k : ℝ, a = k • b)
    (hN : 2 * h < N) (hn : 2 * h ≤ n) {μ ν : Measure K} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (aμ : LostPrinciple.atMost h μ)
    (e : ∀ a, isRoot W a → agreeAlong n a μ ν) : μ = ν := by
  obtain ⟨s, hs, cs⟩ := aμ
  obtain ⟨a, b, ra, rb, off⟩ := two
  by_contra ne
  set T := s.filter fun z => ν.real {z} < μ.real {z} with hT
  have near (c) (rc : isRoot W c) := near_along compact rc.1 (e c rc) cs (by omega)
  set F := s ∪ (finite_cross off T).toFinset with hF
  have cμ : ∀ᵐ p ∂μ, p ∈ F := cs.mono fun p hp => Finset.mem_union_left _ hp
  have cν : ∀ᵐ p ∂ν, p ∈ F := by
    filter_upwards [(near a ra).1, (near b rb).1] with p h1 h2
    by_cases k : p ∈ s
    · exact Finset.mem_union_left _ k
    · exact Finset.mem_union_right _ ((finite_cross off T).mem_toFinset.mpr
        ⟨h1.resolve_left k, h2.resolve_left k⟩)
  set Z := differing μ ν F with hZ
  have sub : T ⊆ Z := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.ne'⟩
  have meet : ∀ c, isRoot W c → ∀ z ∈ Z, ∃ q ∈ T, ∃ k : ℝ,
      (z : EuclideanSpace ℝ (Fin d)) = q + k • c := by
    intro c rc z hz
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hz).2 with l | l
    · exact (near c rc).2 z l
    · have : z ∈ s := by
        by_contra k
        have : μ {z} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr k) (ae_iff.mp cs)
        rw [Measure.real, Measure.real, this] at l
        exact absurd l (not_lt.mpr ENNReal.toReal_nonneg)
      exact ⟨z, Finset.mem_filter.mpr ⟨this, l⟩, 0, by simp⟩
  have pair : ∀ c, isRoot W c → ∀ z ∈ Z, ∃ y ∈ Z, y ≠ z ∧ ∃ k : ℝ,
      (y : EuclideanSpace ℝ (Fin d)) = z + k • c := by
    by_contra np
    push Not at np
    obtain ⟨c, rc, y, hy, alone⟩ := np
    have only (z : K) (hz : z ∈ Z) (k : ℝ) (hk : (y : EuclideanSpace ℝ (Fin d)) = z + k • c) :
        z = y := by
      by_contra d
      exact alone z hz d (-k) (by rw [hk, neg_smul]; abel)
    choose f f1 f2 f3 f4 using exists_square rc.1
    obtain ⟨p1, p2, p3⟩ := exists_prod (a := c) (T.erase y) 2 (fun q : K => f q) (fun q _ => f1 q)
      fun q _ => f2 q
    have z := alone_zero compact cμ cν (e c rc _ (by
        have h1 : (T.erase y).card ≤ T.card := Finset.card_le_card (Finset.erase_subset _ _)
        have h2 : T.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega) p2) hy fun z hz d => by
      obtain ⟨q, hq, k, hk⟩ := meet c rc z hz
      rw [p3]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun c' => d ?_, hq⟩) ((f4 q z).mpr ⟨k, hk⟩)
      subst c'
      exact only z hz (-k) (by rw [hk, neg_smul]; abel)
    rw [p3, Finset.prod_eq_zero_iff] at z
    obtain ⟨q, hq, k⟩ := z
    obtain ⟨k, hk⟩ := (f4 q y).mp k
    exact Finset.ne_of_mem_erase hq (only q (sub (Finset.mem_of_mem_erase hq)) k hk)
  have big := (card (Z.image Subtype.val) (T.image Subtype.val)
    ((differing_nonempty cμ cν ne).image _) (Finset.image_subset_image sub) fun c hc hm z hz => by
      obtain ⟨z, hz', rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, hy, nyz, k⟩ := pair c ⟨hc, hm⟩ z hz'
      obtain ⟨q, hq, l, hl⟩ := meet c ⟨hc, hm⟩ z hz'
      exact ⟨⟨y, Finset.mem_image_of_mem _ hy, fun c => nyz (Subtype.ext c), k⟩, q,
        Finset.mem_image_of_mem _ hq, -l, by rw [hl, neg_smul]; abel⟩).2
  have h1 : (T.image Subtype.val).card ≤ T.card := Finset.card_image_le
  have h2 : T.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

end Mirrors
end ChangingBlocks
