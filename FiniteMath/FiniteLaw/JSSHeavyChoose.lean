module

public import FiniteMath.FiniteLaw.JSSHeavy

@[expose] public section

/-!
# Counting unordered exceptional rows

For row events that depend only on the set of exceptions, use a binomial
coefficient. For a prescribed set of size ℓ, charge its own mass p^ℓ
once, even when the union over graphs is larger than one.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {X V : Type*} [Fintype X] [Fintype V]
variable {μ wRow : X → ℝ} {m ℓ : ℕ} {p σ u : ℝ}

/-- Count choices of an unordered set of size ℓ, including ℓ > m. -/
theorem hitMass_choose_union (hμ : ∀ x, 0 ≤ μ x)
    (E : {s : Finset (Fin m) // s.card = ℓ} → X → Prop) {c : ℝ}
    (hE : ∀ s, hitMass μ (E s) ≤ c) :
    hitMass μ (fun x => ∃ s, E s x) ≤ (m.choose ℓ : ℝ) * c := by
  calc
    _ ≤ ∑ s, hitMass μ (E s) := hitMass_union_le hμ E
    _ ≤ ∑ _ : {s : Finset (Fin m) // s.card = ℓ}, c := sum_le_sum fun s _ => hE s
    _ = _ := by rw [sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]

/-- Prescribing atypicality on a set costs at most one factor p per member. -/
theorem hitMass_atypical_set (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (s : Finset (Fin m))
    (A : Fin m → X → Prop) (hA : ∀ i, hitMass wRow (A i) ≤ p) :
    hitMass (rowProduct wRow) (fun x => ∀ i ∈ s, A i (x i)) ≤ p ^ s.card := by
  simpa only [filter_mem_eq_inter, univ_inter] using
    (hitMass_selected_rows hpos hsum (fun i => i ∈ s) A (fun i _ => hA i))

/-- Binomial version of the atypical threshold bound. -/
theorem hitMass_atypical_rows_choose (R : ℕ) (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1)
    (A : Fin m → X → Prop) (hA : ∀ i, hitMass wRow (A i) ≤ p) :
    hitMass (rowProduct wRow)
      (fun x => ∃ e : Fin R ↪ Fin m, ∀ j, A (e j) (x (e j))) ≤
      (m.choose R : ℝ) * p ^ R := by
  let E := fun (s : {s : Finset (Fin m) // s.card = R}) (x : Fin m → X) =>
    ∀ i ∈ s.val, A i (x i)
  refine le_trans ?_ (hitMass_choose_union (rowProduct_nonneg hpos) E ?_)
  · refine hitMass_mono (rowProduct_nonneg hpos) ?_
    rintro x ⟨e, he⟩
    refine ⟨⟨univ.map e, by rw [card_map, card_univ, Fintype.card_fin]⟩, ?_⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact he j
  · intro s
    exact (hitMass_atypical_set hpos hsum s.val A hA).trans_eq (by rw [s.property])

/-- Independent bounds for two complementary sets of row restrictions. -/
theorem hitMass_pattern_rows (hpos : ∀ x, 0 < wRow x)
    (s : Finset (Fin m)) (A H : Fin m → X → Prop)
    (hA : ∀ i ∈ s, hitMass wRow (A i) ≤ p)
    (hH : ∀ i ∉ s, hitMass wRow (H i) ≤ u) :
    hitMass (rowProduct wRow) (fun x =>
      (∀ i ∈ s, A i (x i)) ∧ (∀ i ∉ s, H i (x i))) ≤ p ^ s.card * u ^ (m - s.card) := by
  let F := fun (i : Fin m) (y : X) => if i ∈ s then A i y else H i y
  calc
    _ ≤ hitMass (rowProduct wRow) (fun x => ∀ i, F i (x i)) := by
      refine hitMass_mono (rowProduct_nonneg hpos) ?_
      rintro x ⟨ha, hh⟩ i
      by_cases hi : i ∈ s
      · simpa [F, hi] using ha i hi
      · simpa [F, hi] using hh i hi
    _ = ∏ i, hitMass wRow (F i) := hitMass_rowProduct wRow F
    _ ≤ ∏ i, if i ∈ s then p else u := by
      refine prod_le_prod₀ (fun i _ => hitMass_nonneg (fun x => (hpos x).le) _) ?_
      intro i _
      by_cases hi : i ∈ s
      · simpa [F, hi] using hA i hi
      · simpa [F, hi] using hH i hi
    _ = _ := by
      rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
        ← compl_eq_univ_sdiff, prod_const, prod_const, card_compl, Fintype.card_fin]

/-- Charge the prescribed exceptional rows even when the graph union is large. -/
theorem heavy_pattern (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (hp : 0 ≤ p) (hu : 0 ≤ u) (s : Finset (Fin m))
    (A : Fin m → X → Prop) (B : V → Prop) (H : Fin m → X → V → Prop)
    (hA : ∀ i, hitMass wRow (A i) ≤ p) (hB : pr B ≤ σ)
    (hH : ∀ v, B v → ∀ i ∉ s, hitMass wRow (fun y => H i y v) ≤ u) :
    hitMass (rowProduct wRow) (fun x =>
      ∃ v, B v ∧ (∀ i ∈ s, A i (x i)) ∧ (∀ i ∉ s, H i (x i) v)) ≤
      p ^ s.card * min 1 (Fintype.card V * σ * u ^ (m - s.card)) := by
  rw [mul_min_of_nonneg _ _ (pow_nonneg hp _), mul_one]
  apply le_min
  · refine (hitMass_mono (rowProduct_nonneg hpos) ?_).trans
      (hitMass_atypical_set hpos hsum s A hA)
    rintro x ⟨_, _, ha, _⟩
    exact ha
  · refine (hitMass_choice_le (rowProduct_nonneg hpos) B
      (fun v x => (∀ i ∈ s, A i (x i)) ∧ (∀ i ∉ s, H i (x i) v)) hB
      (show 0 ≤ p ^ s.card * u ^ (m - s.card) by positivity) ?_).trans_eq (by ring)
    intro v hv
    exact hitMass_pattern_rows hpos s A (fun i y => H i y v)
      (fun i _ => hA i) (hH v hv)

/-- A single charge for the upper tail and an unordered union over exact lower patterns. -/
theorem heavy_rows_choose (R : ℕ) (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (A : Fin m → X → Prop) (B : V → Prop) (G : Fin m → X → V → Prop)
    (hA : ∀ i, hitMass wRow (A i) ≤ p) (hB : pr B ≤ σ)
    (hG : ∀ v, B v → ∀ i, hitMass wRow (fun x => ¬A i x ∧ G i x v) ≤ u) :
    hitMass (rowProduct wRow) (fun x => ∃ v, B v ∧ ∀ i, G i (x i) v) ≤
      (m.choose R : ℝ) * p ^ R +
      ∑ ℓ ∈ range R, (m.choose ℓ : ℝ) *
        (p ^ ℓ * min 1 (Fintype.card V * σ * u ^ (m - ℓ))) := by
  let E := fun x : Fin m → X => ∃ e : Fin R ↪ Fin m, ∀ j, A (e j) (x (e j))
  let H := fun i y v => ¬A i y ∧ G i y v
  let F := fun (ℓ : Fin R) (s : {s : Finset (Fin m) // s.card = ℓ}) (x : Fin m → X) =>
    ∃ v, B v ∧ (∀ i ∈ s.val, A i (x i)) ∧ (∀ i ∉ s.val, H i (x i) v)
  refine le_trans ?_ (add_le_add
    (c := hitMass (rowProduct wRow) (fun x => ∃ ℓ, ∃ s, F ℓ s x))
    (hitMass_atypical_rows_choose R hpos hsum A hA) ?_)
  · refine le_trans ?_ (hitMass_or_le (rowProduct_nonneg hpos) E (fun x => ∃ ℓ, ∃ s, F ℓ s x))
    refine hitMass_mono (rowProduct_nonneg hpos) ?_
    rintro x ⟨v, hv, hx⟩
    let s := univ.filter (fun i => A i (x i))
    by_cases hs : R ≤ s.card
    · exact Or.inl ((atypical_rows_iff (fun i => A i (x i)) R).mpr hs)
    · refine Or.inr ⟨⟨s.card, lt_of_not_ge hs⟩, ⟨s, rfl⟩, v, hv,
        fun i hi => (mem_filter.mp hi).2, ?_⟩
      exact fun i hi => ⟨fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩), hx i⟩
  · refine le_trans (hitMass_union_le (rowProduct_nonneg hpos) (fun ℓ x => ∃ s, F ℓ s x)) ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_le_sum fun ℓ _ => hitMass_choose_union (rowProduct_nonneg hpos) (F ℓ) ?_
    intro s
    exact (heavy_pattern hpos hsum hp hu s.val A B H hA hB
      (fun v hv i _ => hG v hv i)).trans_eq (by rw [s.property])

end JSS
