module

public import FiniteMath.ChangingBlocks.Reports
public import FiniteMath.LostPrinciple.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# The group sizes are enough

Suppose that every nonempty paired set of points of the simplex has at least N points.
Let two laws differ, and let the first be a mixture of few types. Then the points whose
masses differ are finite in number, and one of them is alone among those that agree with
it outside some block. A product of functions of the coordinates outside this block
vanishes at all the other points, and its integrals tell the laws apart.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

/-! ### Polynomials in the coordinates outside a block -/

/-- The squared distance to q in the coordinates outside B. -/
def square (B : Finset ι) (q : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ i ∈ univ.filter (· ∉ B), (MvPolynomial.X i - MvPolynomial.C (q i))^2

/-- The product of the squared distances to the points of Q. -/
def squares (B : Finset ι) (Q : Finset (ι → ℝ)) : MvPolynomial ι ℝ := ∏ q ∈ Q, square B q

theorem eval_square (B : Finset ι) (q p : ι → ℝ) :
    MvPolynomial.eval p (square B q) = ∑ i ∈ univ.filter (· ∉ B), (p i - q i)^2 := by
  simp [square]

theorem eval_squares (B : Finset ι) (Q : Finset (ι → ℝ)) (p : ι → ℝ) :
    MvPolynomial.eval p (squares B Q) =
      ∏ q ∈ Q, ∑ i ∈ univ.filter (· ∉ B), (p i - q i)^2 := by
  simp [squares, eval_square]

theorem squares_nonneg (B : Finset ι) (Q : Finset (ι → ℝ)) (p : ι → ℝ) :
    0 ≤ MvPolynomial.eval p (squares B Q) := by
  rw [eval_squares]
  positivity

/-- The product vanishes exactly at the points that agree with a point of Q outside B. -/
theorem squares_zero (B : Finset ι) (Q : Finset (ι → ℝ)) (p : ι → ℝ) :
    MvPolynomial.eval p (squares B Q) = 0 ↔ ∃ q ∈ Q, ∀ i ∉ B, q i = p i := by
  rw [eval_squares, Finset.prod_eq_zero_iff]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
  constructor
  · intro h i hi
    exact (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h i (by simp [hi])))).symm
  · intro h i hi
    rw [h i (Finset.mem_filter.mp hi).2, sub_self, zero_pow two_ne_zero]

theorem squares_free (B : Finset ι) (Q : Finset (ι → ℝ)) : freeOf B (squares B Q) := by
  intro p q h
  rw [eval_squares, eval_squares]
  refine Finset.prod_congr rfl fun z _ => Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_filter.mp hi).2]

theorem squares_degree (B : Finset ι) (Q : Finset (ι → ℝ)) :
    (squares B Q).totalDegree ≤ 2 * Q.card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 fun q _ => ?_).trans (by rw [smul_eq_mul, mul_comm])
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have := (MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X i : MvPolynomial ι ℝ) (q i)).trans
    (MvPolynomial.totalDegree_X i).le
  omega

/-- A product of one coordinate difference for each point of Q. -/
def lines (i : (ι → ℝ) → ι) (Q : Finset (ι → ℝ)) : MvPolynomial ι ℝ :=
  ∏ q ∈ Q, (MvPolynomial.X (i q) - MvPolynomial.C (q (i q)))

theorem eval_lines (i : (ι → ℝ) → ι) (Q : Finset (ι → ℝ)) (p : ι → ℝ) :
    MvPolynomial.eval p (lines i Q) = ∏ q ∈ Q, (p (i q) - q (i q)) := by
  simp [lines]

theorem lines_degree (i : (ι → ℝ) → ι) (Q : Finset (ι → ℝ)) :
    (lines i Q).totalDegree ≤ Q.card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans (by simp)
  exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le

/-! ### Integrals for laws on finitely many points -/

/-- The integral over a finite set of points is a finite sum. -/
theorem integral_on {μ : Measure (ι → ℝ)} (hμ : isLaw μ) (Z : Finset (ι → ℝ))
    (P : MvPolynomial ι ℝ) :
    ∫ p in (Z : Set (ι → ℝ)), MvPolynomial.eval p P ∂μ =
      ∑ z ∈ Z, μ.real {z} * MvPolynomial.eval z P := by
  rw [setIntegral_finset _ (eval_integrable hμ P).integrableOn]
  rfl

theorem integral_points {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {Z : Finset (ι → ℝ)}
    (c : ∀ᵐ p ∂μ, p ∈ Z) (P : MvPolynomial ι ℝ) :
    ∫ p, MvPolynomial.eval p P ∂μ = ∑ z ∈ Z, μ.real {z} * MvPolynomial.eval z P := by
  rw [← integral_on hμ Z P, Measure.restrict_eq_self_of_ae_mem c]

/-- The points where the masses differ. -/
def differ (μ ν : Measure (ι → ℝ)) (Z : Finset (ι → ℝ)) : Finset (ι → ℝ) :=
  Z.filter fun z => μ.real {z} ≠ ν.real {z}

theorem atom_simplex {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {z : ι → ℝ} (h : μ.real {z} ≠ 0) :
    z ∈ simplex ι := by
  by_contra k
  apply h
  have : μ {z} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr k) (ae_iff.mp hμ.2)
  simp [Measure.real, this]

theorem differ_simplex {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
    {Z : Finset (ι → ℝ)} {z : ι → ℝ} (hz : z ∈ differ μ ν Z) : z ∈ simplex ι := by
  have ne := (Finset.mem_filter.mp hz).2
  by_cases k : μ.real {z} = 0
  · exact atom_simplex hν fun e => ne (k.trans e.symm)
  · exact atom_simplex hμ k

theorem differ_nonempty {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
    {Z : Finset (ι → ℝ)} (cμ : ∀ᵐ p ∂μ, p ∈ Z) (cν : ∀ᵐ p ∂ν, p ∈ Z) (ne : μ ≠ ν) :
    (differ μ ν Z).Nonempty := by
  have := hμ.1
  have := hν.1
  by_contra k
  rw [Finset.not_nonempty_iff_eq_empty] at k
  refine ne (LostPrinciple.eq_of_atoms cμ cν fun z hz => ?_)
  by_contra h
  exact Finset.notMem_empty z (k ▸ Finset.mem_filter.mpr ⟨hz, h⟩)

/-- A polynomial that both laws integrate to the same value cannot vanish at all points
with different masses except one. -/
theorem not_isolated {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
    {Z : Finset (ι → ℝ)} (cμ : ∀ᵐ p ∂μ, p ∈ Z) (cν : ∀ᵐ p ∂ν, p ∈ Z) {P : MvPolynomial ι ℝ}
    (e : ∫ p, MvPolynomial.eval p P ∂μ = ∫ p, MvPolynomial.eval p P ∂ν) {y : ι → ℝ}
    (hy : y ∈ differ μ ν Z)
    (zero : ∀ z ∈ differ μ ν Z, z ≠ y → MvPolynomial.eval z P = 0) :
    MvPolynomial.eval y P = 0 := by
  rw [integral_points hμ cμ, integral_points hν cν, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem y (Finset.mem_filter.mp hy).1, ← sub_mul, mul_eq_zero] at e
  · exact e.resolve_left (sub_ne_zero.mpr (Finset.mem_filter.mp hy).2)
  · intro z hz ne
    rw [← sub_mul]
    by_cases k : μ.real {z} = ν.real {z}
    · rw [k, sub_self, zero_mul]
    · rw [zero z (Finset.mem_filter.mpr ⟨hz, k⟩) ne, mul_zero]

/-! ### Two mixtures -/

/-- If nonempty paired sets on the simplex have more than 2h points, then degree 2h-1 is
enough for two mixtures of at most h types. -/
theorem mixtures_enough {O : Set (Finset ι)} {N h n : ℕ}
    (card : ∀ Z : Finset (ι → ℝ), (∀ z ∈ Z, ∑ i, z i = 1) → Z.Nonempty → paired O Z → N ≤ Z.card)
    (hN : 2*h < N) (hn : 2*h-1 ≤ n) {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
    (aμ : atMost h μ) (aν : atMost h ν) (e : ∀ B ∈ O, agreeFree n B μ ν) : μ = ν := by
  obtain ⟨s, hs, cs⟩ := aμ
  obtain ⟨t, ht, ct⟩ := aν
  by_contra ne
  have cμ : ∀ᵐ p ∂μ, p ∈ s ∪ t := cs.mono fun p hp => Finset.mem_union_left _ hp
  have cν : ∀ᵐ p ∂ν, p ∈ s ∪ t := ct.mono fun p hp => Finset.mem_union_right _ hp
  set Z := differ μ ν (s ∪ t) with hZ
  have small : Z.card ≤ 2*h := by
    have h1 : Z.card ≤ (s ∪ t).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := Finset.card_union_le s t
    omega
  have np : ¬ paired O Z := fun k =>
    absurd (card Z (fun z hz => (differ_simplex hμ hν hz).2) (differ_nonempty hμ hν cμ cν ne) k)
      (by omega)
  unfold paired at np
  push Not at np
  obtain ⟨y, hy, B, hB, alone⟩ := np
  have ex (z : ι → ℝ) : ∃ i, z ∈ Z.erase y → i ∉ B ∧ z i ≠ y i := by
    by_cases hz : z ∈ Z.erase y
    · obtain ⟨i, hi, k⟩ := alone z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
      exact ⟨i, fun _ => ⟨hi, k⟩⟩
    · have : Nonempty ι := by
        by_contra k
        rw [not_nonempty_iff] at k
        have := (differ_simplex hμ hν hy).2
        simp at this
      exact ⟨Classical.arbitrary ι, fun k => absurd k hz⟩
  choose i hi using ex
  have free : freeOf B (lines i (Z.erase y)) := by
    intro p q k
    rw [eval_lines, eval_lines]
    exact Finset.prod_congr rfl fun z hz => by rw [k _ (hi z hz).1]
  have deg : (lines i (Z.erase y)).totalDegree ≤ n := by
    refine (lines_degree _ _).trans ?_
    rw [Finset.card_erase_of_mem hy]
    omega
  have z := not_isolated hμ hν cμ cν (e B hB _ deg free) hy fun z hz k => by
    rw [eval_lines]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨k, hz⟩) (sub_self _)
  rw [eval_lines, Finset.prod_eq_zero_iff] at z
  obtain ⟨q, hq, k⟩ := z
  exact (hi q hq).2 (sub_eq_zero.mp k).symm

/-! ### Every other law -/

/-- The points of the simplex that agree with a point of P outside every block of O are
finite in number, when every slot but one lies outside a block. -/
theorem finite_shadow {O : Set (Finset ι)} (cover : ∃ a, ∀ i ≠ a, ∃ B ∈ O, i ∉ B)
    (P : Finset (ι → ℝ)) :
    {z : ι → ℝ | z ∈ simplex ι ∧ ∀ B ∈ O, ∃ q ∈ P, ∀ i ∉ B, q i = z i}.Finite := by
  obtain ⟨a, ha⟩ := cover
  -- all coordinates except a are among finitely many values, and the sum gives the last one
  refine Set.Finite.of_finite_image (f := fun (z : ι → ℝ) i => if i = a then 0 else z i)
    ((Fintype.piFinset fun i => insert 0 (P.image fun q => q i)).finite_toSet.subset ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    by_cases hi : i = a
    · simp [hi]
    · obtain ⟨B, hB, out⟩ := ha i hi
      obtain ⟨q, hq, k⟩ := hz.2 B hB
      simp only [hi, ite_false]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, k i out⟩)
  · intro y hy z hz k
    have other (i : ι) (hi : i ≠ a) : y i = z i := by simpa [hi] using congrFun k i
    funext i
    by_cases hi : i = a
    · subst hi
      have := hy.1.2.trans hz.1.2.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ z (Finset.mem_univ i),
        Finset.sum_congr rfl fun j hj => other j (Finset.ne_of_mem_erase hj)] at this
      exact add_right_cancel this
    · exact other i hi

/-- Outside the points P where μ has more mass, the other law is carried by points that
agree with a point of P outside the block. -/
theorem carried_near {B : Finset ι} {n : ℕ} {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ)
    (hν : isLaw ν) (e : agreeFree n B μ ν) {s : Finset (ι → ℝ)} (cs : ∀ᵐ p ∂μ, p ∈ s)
    (hn : 2 * s.card ≤ n) :
    (∀ᵐ p ∂ν, p ∈ s ∨ ∃ q ∈ s.filter fun z => ν.real {z} < μ.real {z}, ∀ i ∉ B, q i = p i) ∧
    ∀ p ∈ s, μ.real {p} < ν.real {p} →
      ∃ q ∈ s.filter fun z => ν.real {z} < μ.real {z}, ∀ i ∉ B, q i = p i := by
  set P := s.filter fun z => ν.real {z} < μ.real {z} with hP
  have deg : (squares B P).totalDegree ≤ n :=
    (squares_degree B P).trans
      ((Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset _ _))).trans hn)
  have eq := e _ deg (squares_free B P)
  have ms : MeasurableSet (s : Set (ι → ℝ)) := s.measurableSet
  rw [integral_points hμ cs, ← integral_add_compl ms (eval_integrable hν _),
    integral_on hν] at eq
  -- the integral of the product is a sum of terms that are not negative
  have rest : 0 ≤ ∫ p in (s : Set (ι → ℝ))ᶜ, MvPolynomial.eval p (squares B P) ∂ν :=
    integral_nonneg fun p => squares_nonneg B P p
  have term (z : ι → ℝ) (hz : z ∈ s) :
      0 ≤ (ν.real {z} - μ.real {z}) * MvPolynomial.eval z (squares B P) := by
    by_cases k : ν.real {z} < μ.real {z}
    · rw [(squares_zero B P z).mpr ⟨z, Finset.mem_filter.mpr ⟨hz, k⟩, fun _ _ => rfl⟩, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (not_lt.mp k)) (squares_nonneg B P z)
  have total : ∑ z ∈ s, (ν.real {z} - μ.real {z}) * MvPolynomial.eval z (squares B P) +
      ∫ p in (s : Set (ι → ℝ))ᶜ, MvPolynomial.eval p (squares B P) ∂ν = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have pos := Finset.sum_nonneg term
  constructor
  · have z : ∫ p in (s : Set (ι → ℝ))ᶜ, MvPolynomial.eval p (squares B P) ∂ν = 0 := by linarith
    have := (integral_eq_zero_iff_of_nonneg (fun p => squares_nonneg B P p)
      (eval_integrable hν _).integrableOn).mp z
    rw [Filter.EventuallyEq, ae_restrict_iff' ms.compl] at this
    refine this.mono fun p hp => ?_
    by_cases k : p ∈ s
    · exact Or.inl k
    · exact Or.inr ((squares_zero B P p).mp (hp k))
  · intro p hp k
    have z := (Finset.sum_eq_zero_iff_of_nonneg term).mp (by linarith) p hp
    exact (squares_zero B P p).mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr k).ne')

/-- If the subsets that meet all classes of a nonempty paired set on the simplex have more
than h points, then degree 2h is enough against every other law. -/
theorem laws_enough {O : Set (Finset ι)} (cover : ∃ a, ∀ i ≠ a, ∃ B ∈ O, i ∉ B) {N h n : ℕ}
    (card : ∀ Z P : Finset (ι → ℝ), (∀ z ∈ Z, ∑ i, z i = 1) → Z.Nonempty → paired O Z →
      P ⊆ Z → meets O Z P → N ≤ 2 * P.card)
    (hN : 2*h < N) (hn : 2*h ≤ n) {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
    (aμ : atMost h μ) (e : ∀ B ∈ O, agreeFree n B μ ν) : μ = ν := by
  obtain ⟨s, hs, cs⟩ := aμ
  by_contra ne
  set P := s.filter fun z => ν.real {z} < μ.real {z} with hP
  have near (B : Finset ι) (hB : B ∈ O) := carried_near hμ hν (e B hB) cs (by omega)
  set S := s ∪ (finite_shadow cover P).toFinset with hS
  have cμ : ∀ᵐ p ∂μ, p ∈ S := cs.mono fun p hp => Finset.mem_union_left _ hp
  have cν : ∀ᵐ p ∂ν, p ∈ S := by
    have all : ∀ᵐ p ∂ν, ∀ B : Finset ι, B ∈ O → p ∈ s ∨ ∃ q ∈ P, ∀ i ∉ B, q i = p i := by
      rw [ae_all_iff]
      intro B
      by_cases hB : B ∈ O
      · exact (near B hB).1.mono fun p hp _ => hp
      · exact .of_forall fun p k => absurd k hB
    filter_upwards [all, hν.2] with p hp sp
    by_cases k : p ∈ s
    · exact Finset.mem_union_left _ k
    · exact Finset.mem_union_right _ ((finite_shadow cover P).mem_toFinset.mpr
        ⟨sp, fun B hB => (hp B hB).resolve_left k⟩)
  set Z := differ μ ν S with hZ
  have sub : P ⊆ Z := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.ne'⟩
  have meet : meets O Z P := by
    intro z hz B hB
    obtain ⟨mem, d⟩ := Finset.mem_filter.mp hz
    by_cases k : z ∈ s
    · rcases lt_or_gt_of_ne d with l | l
      · exact (near B hB).2 z k l
      · exact ⟨z, Finset.mem_filter.mpr ⟨k, l⟩, fun _ _ => rfl⟩
    · exact ((finite_shadow cover P).mem_toFinset.mp
        ((Finset.mem_union.mp mem).resolve_left k)).2 B hB
  have pair : paired O Z := by
    by_contra np
    unfold paired at np
    push Not at np
    obtain ⟨y, hy, B, hB, alone⟩ := np
    have only (z : ι → ℝ) (hz : z ∈ Z) (k : ∀ i ∉ B, z i = y i) : z = y := by
      by_contra d
      obtain ⟨i, hi, c⟩ := alone z hz d
      exact c (k i hi)
    have deg : (squares B (P.erase y)).totalDegree ≤ n := by
      refine (squares_degree _ _).trans ?_
      have h1 : (P.erase y).card ≤ P.card := Finset.card_le_card (Finset.erase_subset _ _)
      have h2 : P.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have z := not_isolated hμ hν cμ cν (e B hB _ deg (squares_free B _)) hy fun z hz d => by
      obtain ⟨q, hq, k⟩ := meet z hz B hB
      refine (squares_zero _ _ _).mpr ⟨q, Finset.mem_erase.mpr ⟨fun c => d ?_, hq⟩, k⟩
      exact only z hz fun i hi => by rw [← k i hi, c]
    obtain ⟨q, hq, k⟩ := (squares_zero _ _ _).mp z
    exact Finset.ne_of_mem_erase hq (only q (sub (Finset.mem_of_mem_erase hq)) k)
  have big := card Z P (fun z hz => (differ_simplex hμ hν hz).2)
    (differ_nonempty hμ hν cμ cν ne) pair sub meet
  have : P.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

end ChangingBlocks
