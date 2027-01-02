module

public import Review.BallsBothProof.Combine

@[expose] public section

/-! The factors G and J of the lower bound: how they change when a few groups on the other side are refilled. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace BallsRows
open Finset Filter Topology MeasureTheory
open scoped Classical

/-- The normal tail is Lipschitz with the density at the left end. -/
lemma Q_lip {m u v : ℝ} (hm : 0 ≤ m) (hu : m ≤ u) (hv : m ≤ v) : |BallsGumbel.Q u - BallsGumbel.Q v| ≤ BallsGumbel.phi m * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]; exact this hv hu (le_of_not_ge huv)
  have e : BallsGumbel.Q u - BallsGumbel.Q v = ∫ x in Set.Ioc u v, BallsGumbel.phi x := by
    have i : Integrable BallsGumbel.phi := by rw [← BallsGumbel.phi_pdf]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
    rw [BallsGumbel.Q_int, BallsGumbel.Q_int, ← Set.Ioc_union_Ioi_eq_Ioi huv, setIntegral_union (by
      rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_le.2 hx')) measurableSet_Ioi i.integrableOn i.integrableOn]
    ring
  rw [e]
  have b : ∀ x ∈ Set.Ioc u v, ‖BallsGumbel.phi x‖ ≤ BallsGumbel.phi m := by
    intro x hx
    rw [Real.norm_of_nonneg (BallsGumbel.phi_pos x).le]
    unfold BallsGumbel.phi
    have : m ≤ x := hu.trans hx.1.le
    gcongr
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc u v) (f := BallsGumbel.phi) (C := BallsGumbel.phi m) (by simp) b
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.volume_real_Ioc_of_le huv, abs_sub_comm, abs_of_nonneg (by linarith)]

variable {n h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G}

abbrev avgOf (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (ρ : Fin n → Option G) (X : Table n) (I : Idx n h) : ℝ := BallsGroup.M h p f ρ X I

/-- The profile averages of the columns change little when a few groups of rows are refilled. -/
lemma avg_near {κ l : ℕ} (hρ : ∀ g, size ρ g ≤ κ) {F : Finset G} (hF : #F ≤ l) {p : ℝ} {f : ℕ → ℝ} {B : ℝ}
    (hB : ∀ t ≤ h, |BallsNormal.res h p f t| ≤ B) {X Y : Table n} (o : Off ρ F X Y) (I : Idx n h) :
    |avgOf h p f ρ (flip X) I - avgOf h p f ρ (flip Y) I| ≤ 2 * B * (l * κ) := by
  unfold avgOf BallsGroup.M
  have c := BallsGroup.alike_pos ρ I.1
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos c, div_le_iff₀ c]
  calc _ ≤ ∑ J with BallsGroup.Alike ρ I.1 J, |BallsGroup.W h p f (flip X) J - BallsGroup.W h p f (flip Y) J| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ J with BallsGroup.Alike ρ I.1 J, 2 * B * (l * κ) := by
      refine sum_le_sum fun J hJ => ?_
      exact score_near hρ hF hB o ((BallsGroup.alike_card (mem_filter.1 hJ).2).trans I.2)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- A new column j changes only the averages of the indices that meet the group of j. -/
lemma avg_same {p : ℝ} {f : ℕ → ℝ} {X Y : Table n} {j : Fin n} (o : ∀ i j', j' ≠ j → X i j' = Y i j') {I : Idx n h} (hI : ∀ i ∈ I.1, ρ i ≠ ρ j) :
    avgOf h p f ρ (flip X) I = avgOf h p f ρ (flip Y) I := by
  unfold avgOf BallsGroup.M
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  have a := (mem_filter.1 hJ).2
  have hj : j ∉ J := fun hj => by
    have e := a (ρ j)
    rw [filter_false_of_mem hI, card_empty] at e
    have : j ∈ ({i ∈ J | ρ i = ρ j} : Finset (Fin n)) := mem_filter.2 ⟨hj, rfl⟩
    rw [card_eq_zero.1 e.symm] at this; simp at this
  unfold BallsGroup.W
  refine sum_congr rfl fun i _ => ?_
  congr 1; congr 1; refine filter_congr fun j' hj' => ?_
  show X i j' = true ↔ Y i j' = true
  rw [o i j' fun e => hj (e ▸ hj')]

/-- The indices that meet a group. -/
lemma meet_card (hh : 1 ≤ h) {κ : ℕ} (j : Fin n) (hκ : #{i | ρ i = ρ j} ≤ κ) : #{I : Idx n h | ∃ i ∈ I.1, ρ i = ρ j} ≤ κ * n ^ (h - 1) := by
  have sub : ({I : Idx n h | ∃ i ∈ I.1, ρ i = ρ j} : Finset (Idx n h)).map (Function.Embedding.subtype _) ⊆
      ({i | ρ i = ρ j} : Finset (Fin n)).biUnion fun i => (powersetCard (h - 1) univ).image (insert i) := by
    intro I hI
    obtain ⟨I', h1, rfl⟩ := mem_map.1 hI
    obtain ⟨i, hi, hr⟩ := (mem_filter.1 h1).2
    refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, hr⟩, mem_image.2 ⟨I'.1.erase i, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, insert_erase hi⟩⟩
    rw [card_erase_of_mem hi, I'.2]
  rw [← card_map (Function.Embedding.subtype _)]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ i ∈ ({i | ρ i = ρ j} : Finset (Fin n)), n ^ (h - 1) := by
        refine sum_le_sum fun i _ => card_image_le.trans ?_
        rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_le_pow n _
    _ = #{i | ρ i = ρ j} * n ^ (h - 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hκ

/-- The number m cut to the interval from -s to s. -/
def cut (s m : ℝ) : ℝ := max (-s) (min s m)

lemma cut_mem {s : ℝ} (hs : 0 ≤ s) (m : ℝ) : |cut s m| ≤ s := by
  unfold cut; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
lemma cut_lip (s m m' : ℝ) : |cut s m - cut s m'| ≤ |m - m'| := by
  unfold cut
  rw [max_comm (-s), max_comm (-s) (min s m'), min_comm s, min_comm s]
  refine (abs_max_sub_max_le_abs (min m s) (min m' s) (-s)).trans ?_
  have := abs_min_sub_min_le_max m s m' s
  rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
lemma cut_eq {s m : ℝ} (h : |m| ≤ s) : cut s m = m := by
  unfold cut; rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- The estimated number of active indices, from the clipped profile averages. -/
def guess (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (ρ : Fin n → Option G) (s a : ℝ) (X : Table n) : ℝ :=
  ∑ I : Idx n h, BallsGumbel.Q ((a - cut s (avgOf h p f ρ X I)) / √n)

/-- One new column changes the estimate by little. -/
lemma guess_near (hh : 1 ≤ h) {κ l : ℕ} (hρ : ∀ g, size ρ g ≤ κ) (hn : ∀ i, ρ i ≠ none) {F : Finset G} (hF : #F ≤ l) {p : ℝ} {f : ℕ → ℝ} {B : ℝ}
    (hB : ∀ t ≤ h, |BallsNormal.res h p f t| ≤ B) {X Y : Table n} (o : Off ρ F X Y) {j : Fin n} (oj : ∀ i j', j' ≠ j → X i j' = Y i j')
    {s a m : ℝ} (hs : 0 ≤ s) (n0 : 0 < n) (hm : 0 ≤ m) (hma : m * √n ≤ a - s) :
    |guess h p f ρ s a (flip X) - guess h p f ρ s a (flip Y)| ≤ (κ * n ^ (h - 1) : ℕ) * (BallsGumbel.phi m * (2 * B * (l * κ) / √n)) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n0)
  unfold guess
  rw [← sum_sub_distrib]
  have z : ∑ I : Idx n h, (BallsGumbel.Q ((a - cut s (avgOf h p f ρ (flip X) I)) / √n) - BallsGumbel.Q ((a - cut s (avgOf h p f ρ (flip Y) I)) / √n)) =
      ∑ I : Idx n h with ∃ i ∈ I.1, ρ i = ρ j, (BallsGumbel.Q ((a - cut s (avgOf h p f ρ (flip X) I)) / √n) - BallsGumbel.Q ((a - cut s (avgOf h p f ρ (flip Y) I)) / √n)) := by
    symm
    refine sum_subset (subset_univ _) fun I _ hI => ?_
    have : ∀ i ∈ I.1, ρ i ≠ ρ j := fun i hi e => hI (mem_filter.2 ⟨mem_univ _, i, hi, e⟩)
    rw [avg_same oj this, sub_self]
  rw [z]
  have pp := BallsGumbel.phi_pos m
  calc _ ≤ ∑ I : Idx n h with ∃ i ∈ I.1, ρ i = ρ j, |BallsGumbel.Q ((a - cut s (avgOf h p f ρ (flip X) I)) / √n) - BallsGumbel.Q ((a - cut s (avgOf h p f ρ (flip Y) I)) / √n)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ I : Idx n h with ∃ i ∈ I.1, ρ i = ρ j, BallsGumbel.phi m * (2 * B * (l * κ) / √n) := by
      refine sum_le_sum fun I _ => ?_
      have r : ∀ t, m ≤ (a - cut s t) / √n := fun t => by
        rw [le_div_iff₀ s0]; linarith [(abs_le.1 (cut_mem hs t)).2]
      refine (Q_lip hm (r _) (r _)).trans (mul_le_mul_of_nonneg_left ?_ pp.le)
      rw [← sub_div, abs_div, abs_of_pos s0]
      gcongr
      rw [show a - cut s (avgOf h p f ρ (flip X) I) - (a - cut s (avgOf h p f ρ (flip Y) I)) = cut s (avgOf h p f ρ (flip Y) I) - cut s (avgOf h p f ρ (flip X) I) by ring, abs_sub_comm]
      exact (cut_lip _ _ _).trans (avg_near hρ hF hB o I)
    _ = #{I : Idx n h | ∃ i ∈ I.1, ρ i = ρ j} * (BallsGumbel.phi m * (2 * B * (l * κ) / √n)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have : #{I : Idx n h | ∃ i ∈ I.1, ρ i = ρ j} ≤ κ * n ^ (h - 1) := by
        refine meet_card hh j ?_
        obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hn j)
        rw [hg]; exact hρ g
      gcongr

/-- The largest absolute profile average. -/
def largest (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (ρ : Fin n → Option G) (X : Table n) : ℝ := ⨆ I : Idx n h, |avgOf h p f ρ X I|

lemma largest_ge (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Idx n h) : |avgOf h p f ρ X I| ≤ largest h p f ρ X :=
  le_ciSup (f := fun I : Idx n h => |avgOf h p f ρ X I|) (Set.toFinite _).bddAbove I

lemma largest_near {p : ℝ} {f : ℕ → ℝ} {X Y : Table n} {c : ℝ} (hc : 0 ≤ c) (H : ∀ I : Idx n h, |avgOf h p f ρ X I - avgOf h p f ρ Y I| ≤ c) :
    largest h p f ρ X ≤ largest h p f ρ Y + c := by
  rcases isEmpty_or_nonempty (Idx n h) with e | e
  · unfold largest; rw [Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]; linarith
  · refine ciSup_le fun I => ?_
    have h1 := largest_ge (ρ := ρ) p f Y I
    have h2 := abs_sub_abs_le_abs_sub (avgOf h p f ρ X I) (avgOf h p f ρ Y I)
    linarith [H I]

/-- The factor G that suppresses environments with large averages, L' = eps L. -/
def damp (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (ρ : Fin n → Option G) (Λ L' : ℝ) (X : Table n) : ℝ := Real.exp (-(10 * Λ * clip (largest h p f ρ X / L' - 1)))

lemma damp_near {p : ℝ} {f : ℕ → ℝ} {X Y : Table n} {c Λ L' : ℝ} (hc : 0 ≤ c) (hΛ : 0 ≤ Λ) (hL : 0 < L') (H : ∀ I : Idx n h, |avgOf h p f ρ X I - avgOf h p f ρ Y I| ≤ c) :
    damp h p f ρ Λ L' X ≤ Real.exp (10 * Λ * (c / L')) * damp h p f ρ Λ L' Y := by
  unfold damp
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := largest_near hc fun I => (abs_sub_comm _ _).trans_le (H I)
  have h2 : clip (largest h p f ρ Y / L' - 1) ≤ clip (largest h p f ρ X / L' - 1) + c / L' := by
    refine clip_lip (by positivity) ?_
    have : largest h p f ρ Y / L' ≤ largest h p f ρ X / L' + c / L' := by rw [← add_div]; gcongr
    linarith
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 10 * Λ by positivity)
  linarith

end BallsRows
