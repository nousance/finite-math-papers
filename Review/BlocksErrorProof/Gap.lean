module

public import FiniteMath.ChangingBlocks.Basic
public import FiniteMath.ChangingBlocks.Reports
public import FiniteMath.LostLabels.Average

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Differences of integrals, moments and distances of report laws -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- All labels kept: two results look the same when all counts agree. -/
def kept : Kind ι := fun _ _ x y => ∀ i, count x i = count y i

/-- The event E can be read off the report. -/
def readable (R : Kind ι) (B : Finset ι) {n : ℕ} (E : Finset (Fin n → ι)) : Prop :=
  ∀ x y, R B n x y → (x ∈ E ↔ y ∈ E)

/-- Probability that the results of n trials lie in E. -/
def eventChance (μ : Measure (ι → ℝ)) {n : ℕ} (E : Finset (Fin n → ι)) : ℝ :=
  ∫ p, ∑ x ∈ E, ∏ j, p (x j) ∂μ

/-- Total variation distance of the two report laws for the block B. -/
def distance (R : Kind ι) (B : Finset ι) (n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ :=
  ⨆ E : {E : Finset (Fin n → ι) // readable R B E}, |eventChance μ E.1 - eventChance ν E.1|

/-- The largest distance over all blocks of b slots. -/
def worst (R : Kind ι) (b n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ :=
  ⨆ B : {B : Finset ι // B.card = b}, distance R B.1 n μ ν

/-- Difference of the integrals. -/
def gap (μ ν : Measure (ι → ℝ)) (f : (ι → ℝ) → ℝ) : ℝ := ∫ p, f p ∂μ - ∫ p, f p ∂ν

theorem isLaw.integrable {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f μ := LostLabels.integrable hμ.mixture hf

variable {μ ν : Measure (ι → ℝ)}

theorem gap_add (hμ : isLaw μ) (hν : isLaw ν) {f g : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hg : Continuous g) : gap μ ν (fun p => f p + g p) = gap μ ν f + gap μ ν g := by
  unfold gap
  rw [integral_add (hμ.integrable hf) (hμ.integrable hg),
    integral_add (hν.integrable hf) (hν.integrable hg)]
  ring

omit [Fintype ι] in
theorem gap_mul (c : ℝ) (f : (ι → ℝ) → ℝ) : gap μ ν (fun p => c * f p) = c * gap μ ν f := by
  unfold gap
  rw [integral_const_mul, integral_const_mul, mul_sub]

theorem gap_sum (hμ : isLaw μ) (hν : isLaw ν) {α : Type*} (s : Finset α)
    {f : α → (ι → ℝ) → ℝ} (hf : ∀ a, Continuous (f a)) :
    gap μ ν (fun p => ∑ a ∈ s, f a p) = ∑ a ∈ s, gap μ ν (f a) := by
  unfold gap
  rw [integral_finsetSum _ fun a _ => hμ.integrable (hf a),
    integral_finsetSum _ fun a _ => hν.integrable (hf a), Finset.sum_sub_distrib]

theorem gap_congr (hμ : isLaw μ) (hν : isLaw ν) {f g : (ι → ℝ) → ℝ}
    (h : ∀ p ∈ simplex ι, f p = g p) : gap μ ν f = gap μ ν g := by
  unfold gap
  rw [integral_congr_ae (hμ.2.mono fun p hp => h p hp),
    integral_congr_ae (hν.2.mono fun p hp => h p hp)]

theorem gap_one (hμ : isLaw μ) (hν : isLaw ν) : gap μ ν (fun _ => 1) = 0 := by
  have := hμ.1
  have := hν.1
  simp [gap]

/-! ## Monomials -/

/-- The monomial with exponents a. -/
def mon (a : ι → ℕ) (p : ι → ℝ) : ℝ := ∏ i, p i ^ a i

theorem mon_continuous (a : ι → ℕ) : Continuous (mon a) := by
  unfold mon
  fun_prop

theorem mon_add (a c : ι → ℕ) (p : ι → ℝ) : mon (a+c) p = mon a p * mon c p := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mon_zero (p : ι → ℝ) : mon 0 p = 1 := by simp [mon]

theorem simplex_le_one {p : ι → ℝ} (hp : p ∈ simplex ι) (i : ι) : p i ≤ 1 :=
  hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (mem_univ i)

theorem mon_nonneg {p : ι → ℝ} (hp : p ∈ simplex ι) (a : ι → ℕ) : 0 ≤ mon a p :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hp.1 i) _

theorem mon_le_one {p : ι → ℝ} (hp : p ∈ simplex ι) (a : ι → ℕ) : mon a p ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => pow_nonneg (hp.1 i) _)
    fun i _ => pow_le_one₀ (hp.1 i) (simplex_le_one hp i)

/-- How many j in s have x j = i. -/
def tally {J : Type*} (s : Finset J) (x : J → ι) (i : ι) : ℕ := (s.filter fun j => x j = i).card

theorem prod_tally {J : Type*} (s : Finset J) (x : J → ι) (p : ι → ℝ) :
    ∏ j ∈ s, p (x j) = mon (tally s x) p := by
  unfold mon tally
  rw [← Finset.prod_fiberwise s x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]

theorem sum_tally {J : Type*} (s : Finset J) (x : J → ι) : ∑ i, tally s x i = s.card :=
  (Finset.card_eq_sum_card_fiberwise (f := x) (t := univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

omit [Fintype ι] in
theorem tally_mono {J : Type*} {s t : Finset J} (h : s ⊆ t) (x : J → ι) (i : ι) :
    tally s x i ≤ tally t x i := Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype ι] in
theorem tally_univ {n : ℕ} (x : Fin n → ι) : tally univ x = count x := rfl

theorem prod_count {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) : ∏ j, p (x j) = mon (count x) p :=
  prod_tally univ x p

theorem sum_count {n : ℕ} (x : Fin n → ι) : ∑ i, count x i = n := by
  rw [← tally_univ, sum_tally, card_univ, Fintype.card_fin]

/-- Every vector of counts belongs to some sequence. -/
theorem exists_count : ∀ (n : ℕ) (a : ι → ℕ), ∑ i, a i = n → ∃ x : Fin n → ι, count x = a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    refine ⟨Fin.elim0, funext fun i => ?_⟩
    rw [(Finset.sum_eq_zero_iff.mp ha) i (mem_univ i)]
    simp [count]
  | succ n ih =>
    intro a ha
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra no
      push Not at no
      rw [Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (no i)] at ha
      omega
    obtain ⟨x, hx⟩ := ih (Function.update a i (a i - 1)) (by
      have h1 := Finset.sum_update_of_mem (mem_univ i) a (a i - 1)
      have h2 := Finset.add_sum_erase univ a (mem_univ i)
      rw [Finset.sdiff_singleton_eq_erase] at h1
      rw [h1]; omega)
    refine ⟨Fin.cons i x, funext fun k => ?_⟩
    have := congrFun hx k
    unfold count at this ⊢
    rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← Finset.card_filter, this]
    by_cases h : i = k
    · subst h; simp; omega
    · rw [Function.update_of_ne (Ne.symm h)]; simp [h]

/-! ## Moments -/

/-- Difference of the moments with exponents a. -/
def moment (μ ν : Measure (ι → ℝ)) (a : ι → ℕ) : ℝ := gap μ ν (mon a)

theorem moment_zero (hμ : isLaw μ) (hν : isLaw ν) : moment μ ν 0 = 0 := by
  unfold moment
  rw [show mon (0 : ι → ℕ) = fun _ => 1 from funext mon_zero, gap_one hμ hν]

theorem abs_moment_le (hμ : isLaw μ) (hν : isLaw ν) (a : ι → ℕ) : |moment μ ν a| ≤ 1 := by
  have bound : ∀ {μ : Measure (ι → ℝ)}, isLaw μ → 0 ≤ ∫ p, mon a p ∂μ ∧ ∫ p, mon a p ∂μ ≤ 1 := by
    intro μ hμ
    have := hμ.1
    refine ⟨integral_nonneg_of_ae (hμ.2.mono fun p hp => mon_nonneg hp a), ?_⟩
    have := integral_mono_ae (hμ.integrable (mon_continuous a)) (integrable_const (1:ℝ))
      (hμ.2.mono fun p hp => mon_le_one hp a)
    simpa using this
  have h1 := bound hμ
  have h2 := bound hν
  unfold moment gap
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Sum over all sequences of the absolute differences of their probabilities. -/
def total (μ ν : Measure (ι → ℝ)) (n : ℕ) : ℝ := ∑ x : Fin n → ι, |moment μ ν (count x)|

theorem total_nonneg (n : ℕ) : 0 ≤ total μ ν n := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem seq_moment {n : ℕ} (x : Fin n → ι) :
    gap μ ν (fun p => ∏ j, p (x j)) = moment μ ν (count x) := by
  unfold moment
  congr 1
  exact funext (prod_count x)

/-- With one more trial the sum does not get smaller. -/
theorem total_succ (hμ : isLaw μ) (hν : isLaw ν) (n : ℕ) : total μ ν n ≤ total μ ν (n+1) := by
  unfold total
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => ι).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun x _ => ?_
  have e : moment μ ν (count x) =
      ∑ i, moment μ ν (count ((Fin.consEquiv fun _ : Fin (n+1) => ι) (i, x))) := by
    rw [← seq_moment, ← gap_congr hμ hν (f := fun p => ∑ i, p i * ∏ j, p (x j))
      (fun p hp => by rw [← Finset.sum_mul, hp.2, one_mul]), gap_sum hμ hν _ (by fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← seq_moment]
    congr 1
    funext p
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]
  rw [e]
  exact Finset.abs_sum_le_sum_abs _ _

theorem total_mono (hμ : isLaw μ) (hν : isLaw ν) : Monotone (total μ ν) :=
  monotone_nat_of_le_succ (total_succ hμ hν)

/-- The differences over all sequences add up to zero. -/
theorem sum_moment (hμ : isLaw μ) (hν : isLaw ν) (n : ℕ) :
    ∑ x : Fin n → ι, moment μ ν (count x) = 0 := by
  simp only [← seq_moment]
  rw [← gap_sum hμ hν univ (by fun_prop), ← gap_one hμ hν]
  refine gap_congr hμ hν fun p hp => ?_
  have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset ι)) (fun _ i => p i)
  rw [Fintype.piFinset_univ] at this
  rw [← this, hp.2, Finset.prod_const_one]

theorem moment_le_total {n : ℕ} (x : Fin n → ι) (hμ : isLaw μ) (hν : isLaw ν) :
    2 * |moment μ ν (count x)| ≤ total μ ν n := by
  have h := sum_moment hμ hν n
  rw [← Finset.add_sum_erase _ _ (mem_univ x)] at h
  unfold total
  rw [← Finset.add_sum_erase _ _ (mem_univ x)]
  have := Finset.abs_sum_le_sum_abs (fun x : Fin n → ι => moment μ ν (count x)) (univ.erase x)
  rw [show ∑ y ∈ univ.erase x, moment μ ν (count y) = -moment μ ν (count x) by linarith,
    abs_neg] at this
  linarith

/-! ## Distances -/

theorem eventChance_sub (hμ : isLaw μ) (hν : isLaw ν) {n : ℕ} (E : Finset (Fin n → ι)) :
    eventChance μ E - eventChance ν E = ∑ x ∈ E, moment μ ν (count x) := by
  have := gap_sum hμ hν E (f := fun (x : Fin n → ι) p => ∏ j, p (x j)) (by fun_prop)
  simp only [seq_moment] at this
  exact this

theorem distance_bdd (R : Kind ι) (B : Finset ι) (n : ℕ) :
    BddAbove (Set.range fun E : {E : Finset (Fin n → ι) // readable R B E} =>
      |eventChance μ E.1 - eventChance ν E.1|) := Set.finite_range _ |>.bddAbove

theorem le_distance {R : Kind ι} {B : Finset ι} {n : ℕ} {E : Finset (Fin n → ι)}
    (hE : readable R B E) : |eventChance μ E - eventChance ν E| ≤ distance R B n μ ν :=
  le_ciSup (distance_bdd R B n) ⟨E, hE⟩

theorem distance_nonneg (R : Kind ι) (B : Finset ι) (n : ℕ) : 0 ≤ distance R B n μ ν :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem distance_le {R : Kind ι} {B : Finset ι} {n : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ E : Finset (Fin n → ι), readable R B E → |eventChance μ E - eventChance ν E| ≤ D) :
    distance R B n μ ν ≤ D := Real.iSup_le (fun E => h E.1 E.2) hD

theorem distance_le_worst (R : Kind ι) {B : Finset ι} {b : ℕ} (hB : B.card = b) (n : ℕ) :
    distance R B n μ ν ≤ worst R b n μ ν :=
  le_ciSup (f := fun B : {B : Finset ι // B.card = b} => distance R B.1 n μ ν)
    (Set.finite_range _ |>.bddAbove) ⟨B, hB⟩

theorem worst_nonneg (R : Kind ι) (b n : ℕ) : 0 ≤ worst R b n μ ν :=
  Real.iSup_nonneg fun _ => distance_nonneg _ _ _

theorem pooled_of_lost {B : Finset ι} {n : ℕ} {x y : Fin n → ι} (h : lost B n x y) :
    pooled B n x y := by
  obtain ⟨σ, out, h⟩ := h
  intro i hi
  rw [← h i, out i hi]

/-- Pooling shows no more than unordered counts. -/
theorem pooled_le_lost (B : Finset ι) (n : ℕ) :
    distance pooled B n μ ν ≤ distance lost B n μ ν :=
  distance_le (distance_nonneg _ _ _) fun _ hE => le_distance fun x y h => hE x y (pooled_of_lost h)

theorem worst_pooled_le_lost (b n : ℕ) : worst pooled b n μ ν ≤ worst lost b n μ ν :=
  Real.iSup_le (fun B => (pooled_le_lost _ _).trans (distance_le_worst lost B.2 n))
    (worst_nonneg _ _ _)

/-- With all labels kept the distance is half the sum over all sequences. -/
theorem distance_kept (hμ : isLaw μ) (hν : isLaw ν) (B : Finset ι) (n : ℕ) :
    2 * distance kept B n μ ν = total μ ν n := by
  have zero := sum_moment hμ hν n
  refine le_antisymm ?_ ?_
  · suffices distance kept B n μ ν ≤ total μ ν n / 2 by linarith
    refine distance_le (by linarith [total_nonneg (μ := μ) (ν := ν) n]) fun E _ => ?_
    rw [eventChance_sub hμ hν]
    have h1 := Finset.abs_sum_le_sum_abs (fun x : Fin n → ι => moment μ ν (count x)) E
    have h2 := Finset.abs_sum_le_sum_abs (fun x : Fin n → ι => moment μ ν (count x)) Eᶜ
    have h3 := Finset.sum_add_sum_compl E fun x : Fin n → ι => moment μ ν (count x)
    have h4 := Finset.sum_add_sum_compl E fun x : Fin n → ι => |moment μ ν (count x)|
    rw [show ∑ y ∈ Eᶜ, moment μ ν (count y) = -∑ y ∈ E, moment μ ν (count y) by linarith,
      abs_neg] at h2
    unfold total
    linarith
  · let E : Finset (Fin n → ι) := univ.filter fun x => 0 ≤ moment μ ν (count x)
    have hE : readable kept B E := by
      intro x y h
      simp only [E, Finset.mem_filter, mem_univ, true_and]
      rw [show count x = count y from funext h]
    have h := le_distance (μ := μ) (ν := ν) hE
    rw [eventChance_sub hμ hν] at h
    have h3 := Finset.sum_add_sum_compl E fun x : Fin n → ι => moment μ ν (count x)
    have h4 := Finset.sum_add_sum_compl E fun x : Fin n → ι => |moment μ ν (count x)|
    have p1 : ∑ x ∈ E, |moment μ ν (count x)| = ∑ x ∈ E, moment μ ν (count x) :=
      Finset.sum_congr rfl fun x hx => abs_of_nonneg (Finset.mem_filter.mp hx).2
    have p2 : ∑ x ∈ Eᶜ, |moment μ ν (count x)| = -∑ x ∈ Eᶜ, moment μ ν (count x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => abs_of_neg ?_
      simpa [E] using hx
    unfold total
    linarith [le_abs_self (∑ x ∈ E, moment μ ν (count x))]

end ChangingBlocks
