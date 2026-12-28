module

public import FiniteMath.ChangingBlocks.Basic
public import FiniteMath.LostLabels.Average
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

/-!
# What equal reports say about integrals

Two laws with the same reports for groups of size n and a block B give the same
integral to every polynomial of degree at most n in the coordinates outside B. If only
the labels of B are lost, they give the same integral to every polynomial of degree at
most n that does not change when the slots of B are renamed.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

/-- The polynomial does not change when the slots of B are renamed. -/
def symmetricIn (B : Finset ι) (P : MvPolynomial ι ℝ) : Prop :=
  ∀ σ : Equiv.Perm ι, (∀ i ∉ B, σ i = i) → ∀ p : ι → ℝ,
    MvPolynomial.eval (fun i => p (σ i)) P = MvPolynomial.eval p P

/-- The polynomial is a function of the coordinates outside B. -/
def freeOf (B : Finset ι) (P : MvPolynomial ι ℝ) : Prop :=
  ∀ p q : ι → ℝ, (∀ i ∉ B, p i = q i) → MvPolynomial.eval p P = MvPolynomial.eval q P

theorem freeOf.symmetric {B : Finset ι} {P : MvPolynomial ι ℝ} (h : freeOf B P) :
    symmetricIn B P :=
  fun σ hσ p => h _ _ fun i hi => by rw [hσ i hi]

/-- The two laws give the same integral to all polynomials of degree at most n in the
coordinates outside B. -/
def agreeFree (n : ℕ) (B : Finset ι) (μ ν : Measure (ι → ℝ)) : Prop :=
  ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ n → freeOf B P →
    ∫ p, MvPolynomial.eval p P ∂μ = ∫ p, MvPolynomial.eval p P ∂ν

/-- The same for the polynomials that do not change when the slots of B are renamed. -/
def agreeSymmetric (n : ℕ) (B : Finset ι) (μ ν : Measure (ι → ℝ)) : Prop :=
  ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ n → symmetricIn B P →
    ∫ p, MvPolynomial.eval p P ∂μ = ∫ p, MvPolynomial.eval p P ∂ν

theorem agreeSymmetric.free {n : ℕ} {B : Finset ι} {μ ν : Measure (ι → ℝ)}
    (h : agreeSymmetric n B μ ν) : agreeFree n B μ ν :=
  fun P hP f => h P hP f.symmetric

/-- The laws here are the mixtures of the files on fixed blocks. -/
theorem isLaw.mixture {μ : Measure (ι → ℝ)} (h : isLaw μ) : LostLabels.isMixture μ := h

theorem eval_continuous (P : MvPolynomial ι ℝ) :
    Continuous fun p : ι → ℝ => MvPolynomial.eval p P := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem eval_integrable {μ : Measure (ι → ℝ)} (hμ : isLaw μ) (P : MvPolynomial ι ℝ) :
    Integrable (fun p => MvPolynomial.eval p P) μ :=
  LostLabels.integrable hμ.mixture (eval_continuous P)

/-- For a block that occurs, its probability can be cancelled. -/
theorem sameReports.chances {R : Kind ι} {O : Set (Finset ι)} {w : Finset ι → ℝ}
    (hw : isDraw O w) {n : ℕ} {μ ν : Measure (ι → ℝ)} (h : sameReports R w n μ ν)
    {B : Finset ι} (hB : B ∈ O) (x : Fin n → ι) :
    ∫ p, chance R B x p ∂μ = ∫ p, chance R B x p ∂ν :=
  mul_left_cancel₀ ((hw.2.2 B).mpr hB).ne' (h B x)

/-! ### Lost labels -/

/-- The block B becomes one slot, and every other slot stays. -/
def merge (B : Finset ι) (i : ι) : Option ι := if i ∈ B then none else some i

theorem merge_some {B : Finset ι} {i : ι} (hi : i ∉ B) : merge B i = some i := by
  simp [merge, hi]

theorem merge_eq_some {B : Finset ι} {i j : ι} (h : merge B j = some i) : j = i ∧ i ∉ B := by
  unfold merge at h
  split_ifs at h with k
  obtain rfl := Option.some_injective _ h
  exact ⟨rfl, k⟩

theorem merge_rename (B : Finset ι) (σ : Equiv.Perm ι) :
    (∀ i, merge B (σ i) = merge B i) ↔ ∀ i ∉ B, σ i = i := by
  constructor
  · intro h i hi
    exact (merge_eq_some ((h i).trans (merge_some hi))).1
  · intro h i
    by_cases hi : i ∈ B
    · have : σ i ∈ B := by
        by_contra k
        exact k (by rwa [σ.injective (h _ k)])
      simp [merge, hi, this]
    · rw [h i hi]

theorem lost_alike (B : Finset ι) {n : ℕ} (x y : Fin n → ι) :
    LostLabels.alike (merge B) x y ↔ lost B n x y := by
  unfold LostLabels.alike lost
  simp only [merge_rename]
  rfl

theorem lost_chance (B : Finset ι) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) :
    LostLabels.chance (merge B) x p = chance lost B x p :=
  Finset.sum_congr (Finset.filter_congr fun y _ => lost_alike B x y) fun _ _ => rfl

/-- With the labels of B lost, the reports show the integrals of all polynomials of
degree at most n that are symmetric in B. -/
theorem lost_agree {B : Finset ι} {n : ℕ} {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
    (h : ∀ x : Fin n → ι, ∫ p, chance lost B x p ∂μ = ∫ p, chance lost B x p ∂ν) :
    agreeSymmetric n B μ ν := by
  intro P hP sym
  refine LostLabels.polynomials (c := merge B) hμ.mixture hν.mixture (fun x => ?_) P hP ?_
  · simpa only [LostLabels.report, lost_chance] using h x
  · rintro p q ⟨σ, hσ, e⟩
    rw [← sym σ ((merge_rename B σ).mp hσ) p]
    exact congrArg (fun r => MvPolynomial.eval r P) (funext e)

/-! ### Pooled blocks -/

theorem alike_id {κ : Type*} [Fintype κ] {n : ℕ} (x y : Fin n → κ) :
    LostLabels.alike id x y ↔ ∀ k, LostLabels.count x k = LostLabels.count y k := by
  constructor
  · rintro ⟨σ, hσ, h⟩ k
    rw [← h k]
    exact congrArg _ (hσ k).symm
  · exact fun h => ⟨1, fun _ => rfl, h⟩

theorem count_total {κ : Type*} [Fintype κ] {n : ℕ} (x : Fin n → κ) :
    ∑ k, LostLabels.count x k = n := by
  have := Finset.card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem count_merge (B : Finset ι) {n : ℕ} (x : Fin n → ι) (i : ι) :
    LostLabels.count (fun j => merge B (x j)) (some i) = if i ∈ B then 0 else count x i := by
  unfold LostLabels.count count
  split_ifs with hi
  · rw [Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h => (merge_eq_some h).2 hi
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (merge_eq_some h).1, fun h => by rw [h, merge_some hi]⟩

/-- Two results look the same with B pooled when all counts agree after B became one slot. -/
theorem pooled_alike (B : Finset ι) {n : ℕ} (x y : Fin n → ι) :
    LostLabels.alike id (fun j => merge B (x j)) (fun j => merge B (y j)) ↔ pooled B n x y := by
  rw [alike_id]
  constructor
  · intro h i hi
    simpa [count_merge, hi] using h (some i)
  · intro h
    have s (i : ι) : LostLabels.count (fun j => merge B (x j)) (some i) =
        LostLabels.count (fun j => merge B (y j)) (some i) := by
      rw [count_merge, count_merge]
      split_ifs with hi
      · rfl
      · exact h i hi
    rintro (_ | i)
    · have a := count_total fun j => merge B (x j)
      have b := count_total fun j => merge B (y j)
      rw [Fintype.sum_option] at a b
      rw [Finset.sum_congr rfl fun i _ => s i] at a
      omega
    · exact s i

/-- The slot probabilities after B became one slot. -/
def push (B : Finset ι) (p : ι → ℝ) (k : Option ι) : ℝ := ∑ i with merge B i = k, p i

theorem push_some {B : Finset ι} {i : ι} (hi : i ∉ B) (p : ι → ℝ) : push B p (some i) = p i := by
  unfold push
  rw [Finset.sum_eq_single_of_mem i (by simp [merge_some hi])]
  intro j hj ne
  exact absurd (merge_eq_some (Finset.mem_filter.mp hj).2).1 ne

theorem push_simplex (B : Finset ι) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    push B p ∈ LostLabels.simplex (Option ι) :=
  ⟨fun _ => Finset.sum_nonneg fun i _ => hp.1 i, (Finset.sum_fiberwise _ _ _).trans hp.2⟩

theorem push_continuous (B : Finset ι) : Continuous (push B) := by
  unfold push
  fun_prop

/-- The probability of a result of the trials after B became one slot. -/
theorem push_chance (B : Finset ι) {n : ℕ} (x : Fin n → Option ι) (p : ι → ℝ) :
    LostLabels.chance id x (push B p) =
      ∑ y : Fin n → ι with LostLabels.alike id x (fun j => merge B (y j)), ∏ j, p (y j) := by
  unfold LostLabels.chance push
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun (y : Fin n → ι) j => merge B (y j))
    (t := univ.filter fun y => LostLabels.alike id x y)
    (fun y hy => by simpa using hy)]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have e : (fun j => merge B (y j)) = z := funext h
    exact ⟨e ▸ (Finset.mem_filter.mp hz).2, e⟩
  · exact fun h j => congrFun h.2 j

theorem push_law (B : Finset ι) {μ : Measure (ι → ℝ)} (hμ : isLaw μ) :
    LostLabels.isMixture (μ.map (push B)) := by
  have := hμ.1
  have m : AEMeasurable (push B) μ := (push_continuous B).measurable.aemeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff m).mpr this, ?_⟩
  exact (ae_map_iff m LostLabels.simplex_compact.isClosed.measurableSet).mpr
    (hμ.2.mono fun p hp => push_simplex B hp)

/-- With B pooled, the reports show the integrals of all polynomials of degree at most n
in the coordinates outside B. -/
theorem pooled_agree {B : Finset ι} {n : ℕ} {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ)
    (hν : isLaw ν)
    (h : ∀ x : Fin n → ι, ∫ p, chance pooled B x p ∂μ = ∫ p, chance pooled B x p ∂ν) :
    agreeFree n B μ ν := by
  intro P hP free
  have m (ρ : Measure (ι → ℝ)) : AEMeasurable (push B) ρ :=
    (push_continuous B).measurable.aemeasurable
  have e (p : ι → ℝ) :
      MvPolynomial.eval (push B p) (MvPolynomial.rename some P) = MvPolynomial.eval p P := by
    rw [MvPolynomial.eval_rename]
    exact free _ _ fun i hi => push_some hi p
  have r (x : Fin n → Option ι) :
      LostLabels.report id (μ.map (push B)) x = LostLabels.report id (ν.map (push B)) x := by
    have c (κ : Type _) [Fintype κ] (y : Fin n → κ) : Continuous (LostLabels.chance id y) := by
      unfold LostLabels.chance
      fun_prop
    unfold LostLabels.report
    rw [integral_map (m μ) (c _ x).aestronglyMeasurable,
      integral_map (m ν) (c _ x).aestronglyMeasurable]
    simp only [push_chance]
    by_cases k : ∃ y : Fin n → ι, LostLabels.alike id x (fun j => merge B (y j))
    · obtain ⟨y, hy⟩ := k
      have s (p : ι → ℝ) :
          ∑ z : Fin n → ι with LostLabels.alike id x (fun j => merge B (z j)), ∏ j, p (z j) =
          chance pooled B y p := by
        refine Finset.sum_congr (Finset.filter_congr fun z _ => ?_) fun _ _ => rfl
        rw [← pooled_alike, alike_id, alike_id]
        rw [alike_id] at hy
        simp only [hy]
      simp only [s]
      exact h y
    · push Not at k
      simp [k]
  have fin := LostLabels.polynomials (push_law B hμ) (push_law B hν) r (MvPolynomial.rename some P)
    ((MvPolynomial.totalDegree_rename_le _ _).trans hP) fun p q ⟨σ, hσ, k⟩ => by
      have : p = q := funext fun i => by rw [← k i]; exact congrArg p (hσ i).symm
      rw [this]
  have c := eval_continuous (MvPolynomial.rename some P)
  rw [integral_map (m μ) c.aestronglyMeasurable, integral_map (m ν) c.aestronglyMeasurable] at fin
  simpa only [e] using fin

end ChangingBlocks
