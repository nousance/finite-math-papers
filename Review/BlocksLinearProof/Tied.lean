module

public import Review.BlocksErrorProof.Main
public import FiniteMath.ChangingBlocks.PairsChance

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Blocks of equal counts are read off a report -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- The sum of k(k-1)/2 over the nearly equal parts k of m. -/
def degree (m b : ℕ) : ℕ := ∑ j ∈ range (b-1), ((m+j)/(b-1)).choose 2

theorem degree_succ (m : ℕ) {b : ℕ} (hb : 2 ≤ b) : degree (m+1) b = degree m b + m/(b-1) := by
  have hc : 0 < b-1 := by omega
  have h := Finset.sum_range_succ (fun j => ((m+j)/(b-1)).choose 2) (b-1)
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_div_right m hc,
    show (m/(b-1)+1).choose 2 = m/(b-1) + (m/(b-1)).choose 2 by
      rw [Nat.choose_succ_succ' (m/(b-1)) 1, Nat.choose_one_right]] at h
  have e : degree (m+1) b = ∑ j ∈ range (b-1), ((m+(j+1))/(b-1)).choose 2 :=
    Finset.sum_congr rfl fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]
  rw [e]
  unfold degree
  omega

/-- If no value occurs b times, the sum of the exponents is at least d(m, b). -/
theorem degree_le_sum {b : ℕ} (hb : 2 ≤ b) (g : ι → ℕ) : ∀ (m : ℕ) (T : Finset ι), T.card = m →
    (∀ t, (T.filter fun i => g i = t).card < b) → degree m b ≤ ∑ i ∈ T, g i := by
  intro m
  induction m with
  | zero =>
    intro T hT _
    refine (Finset.sum_eq_zero fun j hj => ?_).trans_le (Nat.zero_le _)
    rw [Nat.zero_add, Nat.div_eq_of_lt (Finset.mem_range.mp hj)]; rfl
  | succ m ih =>
    intro T hT few
    obtain ⟨i, hi, top⟩ := T.exists_max_image g (Finset.card_pos.mp (by omega))
    have size : m + 1 ≤ (b-1) * (range (g i + 1)).card := by
      rw [← hT]
      refine Finset.card_le_mul_card_image_of_maps_to (f := g) (fun j hj => ?_) (b-1)
        fun t _ => ?_
      · simpa [Nat.lt_succ_iff] using top j hj
      · have := few t; omega
    rw [card_range] at size
    have : m/(b-1) ≤ g i := by
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      rw [Nat.mul_comm, Nat.succ_eq_add_one]; omega
    rw [degree_succ m hb, ← Finset.add_sum_erase T g hi, Nat.add_comm]
    refine Nat.add_le_add this (ih _ (by rw [Finset.card_erase_of_mem hi, hT]; omega) fun t => ?_)
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (few t)
    exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)

/-- Below d(m, b) trials every vector of counts has a block of b equal counts. -/
theorem exists_tie {b n : ℕ} (hb : 2 ≤ b) (hn : n < degree (Fintype.card ι) b) {g : ι → ℕ}
    (hg : ∑ i, g i = n) : ∃ B : Finset ι, B.card = b ∧ ∃ t, ∀ i ∈ B, g i = t := by
  by_contra no
  have := degree_le_sum hb g _ univ rfl fun t => by
    by_contra h
    obtain ⟨B, hB, c⟩ := Finset.exists_subset_card_eq (not_lt.mp h)
    exact no ⟨B, c, t, fun i hi => (Finset.mem_filter.mp (hB hi)).2⟩
  rw [card_univ, hg] at this
  omega

/-- The number of blocks of b slots with equal counts. -/
def ties (b : ℕ) (a : ι → ℕ) : ℕ :=
  ∑ j ∈ range (∑ i, a i + 1), (univ.filter fun i => a i = j).card.choose b

theorem ties_card {b : ℕ} (hb : 1 ≤ b) (a : ι → ℕ) : ties b a =
    ((univ.powersetCard b).filter fun B : Finset ι => ∃ t, ∀ i ∈ B, a i = t).card := by
  have e : (univ.powersetCard b).filter (fun B : Finset ι => ∃ t, ∀ i ∈ B, a i = t) =
      (range (∑ i, a i + 1)).biUnion fun j => (univ.filter fun i => a i = j).powersetCard b := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hB⟩, t, ht⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
      exact ⟨t, by have := le_total_degree a i; rw [ht i hi] at this; omega,
        fun i hi => Finset.mem_filter.mpr ⟨mem_univ _, ht i hi⟩, hB⟩
    · rintro ⟨t, _, sub, hB⟩
      exact ⟨⟨Finset.subset_univ _, hB⟩, t, fun i hi => (Finset.mem_filter.mp (sub hi)).2⟩
  rw [e, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ => (Finset.card_powersetCard _ _).symm
  · intro j _ k _ jk
    rw [Function.onFun, Finset.disjoint_left]
    intro B h1 h2
    obtain ⟨s1, c1⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨s2, _⟩ := Finset.mem_powersetCard.mp h2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    exact jk ((Finset.mem_filter.mp (s1 hi)).2.symm.trans (Finset.mem_filter.mp (s2 hi)).2)

variable {μ ν : Measure (ι → ℝ)}

/-- If the results in A can be told apart by the report up to their counts, their
differences add up to at most twice the distance. -/
theorem visible_sum (hμ : isLaw μ) (hν : isLaw ν) {R : Kind ι} {B : Finset ι} {n : ℕ}
    (A : Finset (Fin n → ι)) (hA : ∀ x y, R B n x y → (x ∈ A ↔ y ∈ A))
    (same : ∀ x ∈ A, ∀ y, R B n x y → count x = count y) :
    ∑ x ∈ A, |moment μ ν (count x)| ≤ 2 * distance R B n μ ν := by
  have side : ∀ P : ℝ → Prop, readable R B (A.filter fun x => P (moment μ ν (count x))) := by
    intro P x y h
    rw [Finset.mem_filter, Finset.mem_filter, hA x y h]
    refine and_congr_right fun hy => ?_
    rw [same x ((hA x y h).mpr hy) y h]
  have p := le_distance (μ := μ) (ν := ν) (side fun t => 0 ≤ t)
  have q := le_distance (μ := μ) (ν := ν) (side fun t => ¬ 0 ≤ t)
  rw [eventChance_sub hμ hν] at p q
  rw [← Finset.sum_filter_add_sum_filter_not A fun x => 0 ≤ moment μ ν (count x)]
  rw [Finset.sum_congr rfl fun x hx => abs_of_nonneg (Finset.mem_filter.mp hx).2,
    Finset.sum_congr (s₁ := A.filter fun x => ¬ 0 ≤ moment μ ν (count x)) rfl
      fun x hx => abs_of_neg (not_le.mp (Finset.mem_filter.mp hx).2), Finset.sum_neg_distrib]
  have p' : ∑ x ∈ A with 0 ≤ moment μ ν (count x), moment μ ν (count x) ≤ distance R B n μ ν := by
    convert (le_abs_self _).trans p
  have q' : -∑ x ∈ A with ¬ 0 ≤ moment μ ν (count x), moment μ ν (count x) ≤
      distance R B n μ ν := by
    convert (neg_le_abs _).trans q
  linarith

/-- Every result is seen for at least K blocks. -/
theorem average_blocks (hμ : isLaw μ) (hν : isLaw ν) {R : Kind ι} {b n K : ℕ}
    (A : Finset ι → Finset (Fin n → ι)) (hA : ∀ B x y, R B n x y → (x ∈ A B ↔ y ∈ A B))
    (same : ∀ B, ∀ x ∈ A B, ∀ y, R B n x y → count x = count y)
    (many : ∀ x : Fin n → ι, K ≤ ((univ.powersetCard b).filter fun B => x ∈ A B).card) :
    K * labelled n μ ν ≤ (Fintype.card ι).choose b * worst R b n μ ν := by
  have h1 : (K:ℝ) * total μ ν n ≤
      ∑ B ∈ univ.powersetCard b, ∑ x ∈ A B, |moment μ ν (count x)| := by
    have : ∑ B ∈ univ.powersetCard b, ∑ x ∈ A B, |moment μ ν (count x)| =
        ∑ x : Fin n → ι, (((univ.powersetCard b).filter fun B => x ∈ A B).card : ℝ) *
          |moment μ ν (count x)| := by
      have e : ∀ B, ∑ x ∈ A B, |moment μ ν (count x)| =
          ∑ x : Fin n → ι, if x ∈ A B then |moment μ ν (count x)| else 0 := fun B => by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
      simp only [e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast many x) (abs_nonneg _)
  have h2 : ∑ B ∈ univ.powersetCard b, ∑ x ∈ A B, |moment μ ν (count x)| ≤
      ∑ _B ∈ (univ : Finset ι).powersetCard b, 2 * worst R b n μ ν :=
    Finset.sum_le_sum fun B hB => (visible_sum hμ hν (A B) (hA B) (same B)).trans
      (mul_le_mul_of_nonneg_left (distance_le_worst R (Finset.mem_powersetCard.mp hB).2 n)
        (by norm_num))
  rw [Finset.sum_const, Finset.card_powersetCard, card_univ, nsmul_eq_mul] at h2
  rw [← labelled_total hμ hν] at h1
  linarith

theorem lost_tie {B : Finset ι} {n : ℕ} {x y : Fin n → ι} (h : lost B n x y) {t : ℕ}
    (ht : ∀ i ∈ B, count x i = t) : count x = count y := by
  obtain ⟨σ, out, h⟩ := h
  funext i
  rw [← h i]
  by_cases hi : i ∈ B
  · have : σ i ∈ B := by
      by_contra no
      have := σ.injective (out _ no)
      exact no (this.symm ▸ hi)
    rw [ht i hi, ht _ this]
  · rw [out i hi]

theorem lost_symm {B : Finset ι} {n : ℕ} {x y : Fin n → ι} (h : lost B n x y) : lost B n y x := by
  obtain ⟨σ, out, h⟩ := h
  exact ⟨σ.symm, symm_fixes out, fun i => by rw [← h (σ.symm i), σ.apply_symm_apply]⟩

/-- Lost labels: ties count. -/
theorem lost_bound (hμ : isLaw μ) (hν : isLaw ν) {b n K : ℕ} (hb : 1 ≤ b)
    (hK : ∀ a : ι → ℕ, ∑ i, a i = n → K ≤ ties b a) :
    K * labelled n μ ν ≤ (Fintype.card ι).choose b * worst lost b n μ ν := by
  refine average_blocks hμ hν (fun B => univ.filter fun x => ∃ t, ∀ i ∈ B, count x i = t)
    (fun B x y h => ?_) (fun B x hx y h => ?_) fun x => ?_
  · simp only [Finset.mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, lost_tie h ht ▸ ht⟩
    · rintro ⟨t, ht⟩; exact ⟨t, lost_tie (lost_symm h) ht ▸ ht⟩
  · obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hx).2
    exact lost_tie h ht
  · simp only [Finset.mem_filter, mem_univ, true_and]
    rw [← ties_card hb]
    exact hK _ (sum_count x)

theorem pooled_zero {B : Finset ι} {n : ℕ} {x y : Fin n → ι} (h : pooled B n x y)
    (hx : ∀ i ∈ B, count x i = 0) : count x = count y := by
  have a := sum_count x
  have c := sum_count y
  rw [← Finset.sum_add_sum_compl B] at a c
  rw [Finset.sum_eq_zero hx] at a
  have e : ∑ i ∈ Bᶜ, count x i = ∑ i ∈ Bᶜ, count y i :=
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_compl.mp hi)
  have z : ∑ i ∈ B, count y i = 0 := by omega
  funext i
  by_cases hi : i ∈ B
  · rw [hx i hi, (Finset.sum_eq_zero_iff.mp z) i hi]
  · exact h i hi

/-- Pooled blocks: blocks without a hit. -/
theorem pooled_bound (hμ : isLaw μ) (hν : isLaw ν) {b n : ℕ} :
    (Fintype.card ι - n).choose b * labelled n μ ν ≤
      (Fintype.card ι).choose b * worst pooled b n μ ν := by
  refine average_blocks hμ hν (fun B => univ.filter fun x => ∀ i ∈ B, count x i = 0)
    (fun B x y h => ?_) (fun B x hx y h => ?_) fun x => ?_
  · simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨fun hx => pooled_zero h hx ▸ hx,
      fun hy => pooled_zero (fun i hi => (h i hi).symm) hy ▸ hy⟩
  · exact pooled_zero h (Finset.mem_filter.mp hx).2
  · have e : (univ.powersetCard b).filter (fun B : Finset ι =>
        x ∈ univ.filter fun x : Fin n → ι => ∀ i ∈ B, count x i = 0) =
        (univ.filter fun i => count x i = 0).powersetCard b := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_univ, true_and,
        Finset.subset_iff]
      tauto
    rw [e, Finset.card_powersetCard]
    refine Nat.choose_le_choose b ?_
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) fun i => count x i = 0
    have h2 : (univ.filter fun i => ¬ count x i = 0).card ≤ ∑ i, count x i := by
      rw [Finset.card_filter]
      exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    rw [sum_count] at h2
    rw [card_univ] at h1
    omega

end ChangingBlocks
