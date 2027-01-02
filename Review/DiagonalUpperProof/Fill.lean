module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Matchings that saturate one side

An exact count along all orders of exposure, in place of the entropy of a random order. A set R of rows is still free, the
other rows are matched as in τ. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace DiagonalUpper
open Finset
open scoped Nat Classical

variable {α β : Type} [Fintype α] [Fintype β]

/-- The injections that agree with τ outside R and use entries of G inside R. -/
def fill (G : α → β → Prop) (R : Finset α) (τ : α → β) : Finset (α → β) :=
  {f | (∀ i, i ∉ R → f i = τ i) ∧ (∀ i ∈ R, G i (f i)) ∧ Function.Injective f}

/-- The number of free neighbours of row j. -/
def free (G : α → β → Prop) (R : Finset α) (τ : α → β) (j : α) : ℕ := #{k | G j k ∧ ∀ i, i ∉ R → τ i ≠ k}

/-- The number of neighbours of row j among the columns that f gives to R. -/
def hits (G : α → β → Prop) (R : Finset α) (f : α → β) (j : α) : ℕ := #{i ∈ R | G j (f i)}

/-- The sum of log D, log (D-1), ..., with k terms. -/
def logs (D k : ℕ) : ℝ := ∑ t ∈ range k, Real.log ((D - t : ℕ) : ℝ)

/-- Its average. -/
def phi (D k : ℕ) : ℝ := logs D k / k

lemma mul_phi (D k : ℕ) : k * phi D k = logs D k := by
  unfold phi
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp [logs]
  · have : (k : ℝ) ≠ 0 := by positivity
    field_simp

lemma logs_succ {D k : ℕ} (hk : 1 ≤ k) : Real.log D + logs (D - 1) (k - 1) = logs D k := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  unfold logs
  rw [Nat.add_sub_cancel, sum_range_succ', Nat.sub_zero, add_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [show D - 1 - t = D - (t + 1) by omega]

variable {G : α → β → Prop} {R : Finset α} {τ f : α → β}

lemma mem_fill : f ∈ fill G R τ ↔ (∀ i, i ∉ R → f i = τ i) ∧ (∀ i ∈ R, G i (f i)) ∧ Function.Injective f := by simp [fill]

lemma free_eq (h : ∀ i, i ∉ R → f i = τ i) (j : α) : free G R f j = free G R τ j := by
  unfold free
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

lemma free_erase (hf : Function.Injective f) {i : α} (hi : i ∈ R) (j : α) :
    free G (R.erase i) f j = free G R f j - if G j (f i) then 1 else 0 := by
  have e : (univ.filter fun k => G j k ∧ ∀ l, l ∉ R.erase i → f l ≠ k) =
      (univ.filter fun k => G j k ∧ ∀ l, l ∉ R → f l ≠ k).erase (f i) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun c => h2 i (by simp) c.symm, h1, fun l hl => h2 l fun c => hl c.2⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h1, fun l hl => ?_⟩
      by_cases c : l = i
      · subst c; exact Ne.symm h0
      · exact h2 l fun d => hl ⟨c, d⟩
  unfold free
  rw [e]
  split_ifs with h
  · rw [card_erase_of_mem]
    refine mem_filter.2 ⟨mem_univ _, h, fun l hl c => hl ?_⟩
    rw [hf c]; exact hi
  · rw [erase_eq_of_notMem (by simp [h]), Nat.sub_zero]

lemma hits_erase {i : α} (hi : i ∈ R) (j : α) : hits G (R.erase i) f j = hits G R f j - if G j (f i) then 1 else 0 := by
  unfold hits
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.2 ⟨hi, h⟩)]
  · rw [erase_eq_of_notMem (by simp [h]), Nat.sub_zero]

/-- The fillings with the value of f at i. -/
lemma fill_erase {i : α} (hi : i ∈ R) (hf : f ∈ fill G R τ) :
    fill G (R.erase i) f = {g ∈ fill G R τ | g i = f i} := by
  ext g
  rw [mem_filter, mem_fill, mem_fill]
  rw [mem_fill] at hf
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e := h1 i (by simp)
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_, h3⟩, e⟩
    · rw [h1 j (fun c => hj (mem_of_mem_erase c)), hf.1 j hj]
    · rcases eq_or_ne j i with rfl | c
      · rw [e]; exact hf.2.1 j hj
      · exact h2 j (mem_erase.2 ⟨c, hj⟩)
  · rintro ⟨⟨h1, h2, h3⟩, e⟩
    refine ⟨fun j hj => ?_, fun j hj => h2 j (mem_of_mem_erase hj), h3⟩
    rcases eq_or_ne j i with rfl | c
    · exact e
    · have : j ∉ R := fun d => hj (mem_erase.2 ⟨c, d⟩)
      rw [h1 j this, hf.1 j this]

/-- The number of ways left after row i has been matched as in f. -/
def left (G : α → β → Prop) (R : Finset α) (f : α → β) (i : α) : ℝ := #(fill G (R.erase i) f)

lemma self_mem {i : α} (hf : f ∈ fill G R τ) : f ∈ fill G (R.erase i) f :=
  mem_fill.2 ⟨fun _ _ => rfl, fun j hj => (mem_fill.1 hf).2.1 j (mem_of_mem_erase hj), (mem_fill.1 hf).2.2⟩

lemma left_pos {i : α} (hf : f ∈ fill G R τ) : 0 < left G R f i := by
  unfold left; exact_mod_cast card_pos.2 ⟨f, self_mem hf⟩

/-- Sums over the matchings by the value at i. -/
lemma by_value {i : α} (hi : i ∈ R) (u : (α → β) → ℝ) :
    ∑ f ∈ fill G R τ, u f = ∑ f ∈ fill G R τ, (∑ g ∈ fill G (R.erase i) f, u g) / left G R f i := by
  rw [← sum_fiberwise_of_maps_to (t := (fill G R τ).image fun f => f i) (g := fun f => f i) (fun f hf => mem_image_of_mem _ hf) u,
    ← sum_fiberwise_of_maps_to (t := (fill G R τ).image fun f => f i) (g := fun f => f i) (fun f hf => mem_image_of_mem _ hf)
      fun f => (∑ g ∈ fill G (R.erase i) f, u g) / left G R f i]
  apply sum_congr rfl
  intro k hk
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hk
  have p := left_pos (i := i) hf
  have c : ∀ g ∈ fill G (R.erase i) f, (∑ h ∈ fill G (R.erase i) g, u h) / left G R g i =
      (∑ g ∈ fill G (R.erase i) f, u g) / left G R f i := by
    intro g hg
    rw [fill_erase hi hf] at hg
    have : fill G (R.erase i) g = fill G (R.erase i) f := by
      rw [fill_erase hi (mem_filter.1 hg).1, fill_erase hi hf, (mem_filter.1 hg).2]
    simp only [left, this]
  rw [← fill_erase hi hf, sum_congr rfl c, sum_const, nsmul_eq_mul]
  unfold left at *; field_simp

/-- Row i has a free neighbour for each value it takes. -/
lemma recip {i : α} (hi : i ∈ R) : ∑ f ∈ fill G R τ, 1 / left G R f i ≤ free G R τ i ∧
    (∑ f ∈ fill G R τ, 1 / left G R f i = free G R τ i → ∀ k, G i k → (∀ l, l ∉ R → τ l ≠ k) → ∃ f ∈ fill G R τ, f i = k) := by
  have e : ∑ f ∈ fill G R τ, 1 / left G R f i = #((fill G R τ).image fun f => f i) := by
    rw [← sum_fiberwise_of_maps_to (t := (fill G R τ).image fun f => f i) (g := fun f => f i) (fun f hf => mem_image_of_mem _ hf)]
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)), sum_const, nsmul_eq_mul, mul_one]
    intro k hk
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hk
    have p := left_pos (i := i) hf
    rw [← fill_erase hi hf, sum_congr rfl (g := fun _ => 1 / left G R f i), sum_const, nsmul_eq_mul]
    · unfold left at *; field_simp
    · intro g hg
      rw [fill_erase hi hf] at hg
      have : fill G (R.erase i) g = fill G (R.erase i) f := by
        rw [fill_erase hi (mem_filter.1 hg).1, fill_erase hi hf, (mem_filter.1 hg).2]
      simp only [left, this]
  have s : (fill G R τ).image (fun f => f i) ⊆ univ.filter fun k => G i k ∧ ∀ l, l ∉ R → τ l ≠ k := by
    intro k hk
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hk
    obtain ⟨h1, h2, h3⟩ := mem_fill.1 hf
    refine mem_filter.2 ⟨mem_univ _, h2 i hi, fun l hl c => hl ?_⟩
    rw [← h1 l hl] at c
    rw [h3 c]; exact hi
  rw [e]
  refine ⟨by unfold free; exact_mod_cast card_le_card s, fun h k h1 h2 => ?_⟩
  have := eq_of_subset_of_card_le s (by unfold free at h; exact (by exact_mod_cast h.symm.le))
  have k1 : k ∈ (fill G R τ).image (fun f => f i) := by rw [this]; exact mem_filter.2 ⟨mem_univ _, h1, h2⟩
  obtain ⟨f, hf, e⟩ := mem_image.1 k1
  exact ⟨f, hf, e⟩

lemma free_pos {i : α} (hi : i ∈ R) (hf : f ∈ fill G R τ) : 1 ≤ free G R τ i := by
  obtain ⟨h1, h2, h3⟩ := mem_fill.1 hf
  rw [← free_eq h1]
  refine card_pos.2 ⟨f i, mem_filter.2 ⟨mem_univ _, h2 i hi, fun l hl c => hl ?_⟩⟩
  rw [h3 c]; exact hi

/-- One row, with the case of equality. -/
lemma row_step {i : α} (hi : i ∈ R) :
    (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) ≤ ∑ f ∈ fill G R τ, (Real.log (free G R τ i) + Real.log (left G R f i)) ∧
    ((#(fill G R τ) : ℝ) * Real.log #(fill G R τ) = ∑ f ∈ fill G R τ, (Real.log (free G R τ i) + Real.log (left G R f i)) →
      (∀ f ∈ fill G R τ, left G R f i * free G R τ i = #(fill G R τ)) ∧
      ∀ k, G i k → (∀ l, l ∉ R → τ l ≠ k) → (fill G R τ).Nonempty → ∃ f ∈ fill G R τ, f i = k) := by
  rcases (fill G R τ).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have M0 : (0 : ℝ) < #(fill G R τ) := by exact_mod_cast card_pos.2 h0
  have r0 : (0 : ℝ) < free G R τ i := by
    obtain ⟨f, hf⟩ := h0
    exact_mod_cast free_pos hi hf
  set M : ℝ := (#(fill G R τ) : ℝ) with hM
  set r : ℝ := (free G R τ i : ℝ) with hr
  have pt : ∀ f ∈ fill G R τ, Real.log M - (Real.log r + Real.log (left G R f i)) = Real.log (M / r * (1 / left G R f i)) := by
    intro f hf
    have a := left_pos (i := i) hf
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div M0.ne' r0.ne', Real.log_div one_ne_zero a.ne', Real.log_one]
    ring
  have ub : ∀ f ∈ fill G R τ, Real.log (M / r * (1 / left G R f i)) ≤ M / r * (1 / left G R f i) - 1 := by
    intro f hf
    have a := left_pos (i := i) hf
    exact Real.log_le_sub_one_of_pos (by positivity)
  have total : ∑ f ∈ fill G R τ, (M / r * (1 / left G R f i) - 1) = M / r * (∑ f ∈ fill G R τ, 1 / left G R f i) - M := by
    rw [sum_sub_distrib, ← mul_sum]; simp [hM]
  have le0 : M / r * (∑ f ∈ fill G R τ, 1 / left G R f i) - M ≤ 0 := by
    have := (recip (G := G) (τ := τ) hi).1
    calc _ ≤ M / r * r - M := by gcongr
      _ = 0 := by field_simp; ring
  have diff : M * Real.log M - ∑ f ∈ fill G R τ, (Real.log r + Real.log (left G R f i)) =
      ∑ f ∈ fill G R τ, Real.log (M / r * (1 / left G R f i)) := by
    rw [← sum_congr rfl pt, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have S := sum_le_sum ub
  refine ⟨by linarith, fun h => ⟨fun f hf => ?_, fun k k1 k2 _ => ?_⟩⟩
  · have eq := (sum_eq_sum_iff_of_le ub).1 (by linarith) f hf
    have a := left_pos (i := i) hf
    by_contra c
    have := Real.log_lt_sub_one_of_pos (show 0 < M / r * (1 / left G R f i) by positivity) (by
      intro d; apply c; field_simp at d; linarith)
    linarith
  · apply (recip hi).2 _ k k1 k2
    have : M / r * (∑ f ∈ fill G R τ, 1 / left G R f i) = M := by linarith
    field_simp at this ⊢
    simpa [hr] using this

end DiagonalUpper
