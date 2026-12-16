module

public import FiniteMath.FiniteLaw.JSSRows

@[expose] public section

/-!
# Rare graph choices with a bounded number of exceptional rows

The results use product weights for arrays and normalized counting for
the graph choices. All the more expensive graph estimates are hypotheses.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {X V : Type*} [Fintype X] [Fintype V]
variable {μ wRow : X → ℝ} {m ℓ R : ℕ} {p σ u : ℝ}

/-- Count injective lists by all lists, including empty lists. -/
theorem row_embeddings_card_le (m ℓ : ℕ) :
    (Fintype.card (Fin ℓ ↪ Fin m) : ℝ) ≤ (m : ℝ) ^ ℓ := by
  have hc := Fintype.card_le_of_injective
    (fun e : Fin ℓ ↪ Fin m => (e : Fin ℓ → Fin m)) Function.Embedding.coe_injective
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  exact_mod_cast hc

/-- A uniform upper bound for each list of ℓ exceptional row positions. -/
theorem hitMass_embedding_union (hμ : ∀ x, 0 ≤ μ x)
    (E : (Fin ℓ ↪ Fin m) → X → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ e, hitMass μ (E e) ≤ c) :
    hitMass μ (fun x => ∃ e, E e x) ≤ (m : ℝ) ^ ℓ * c := by
  calc
    _ ≤ ∑ e, hitMass μ (E e) := hitMass_union_le hμ E
    _ ≤ ∑ _ : Fin ℓ ↪ Fin m, c := sum_le_sum fun e _ => hE e
    _ = Fintype.card (Fin ℓ ↪ Fin m) * c := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_embeddings_card_le m ℓ) hc

/-- Allow the cost of one prescribed set of exceptions to depend on its size. -/
theorem hitMass_exception_union (R : ℕ) (hμ : ∀ x, 0 ≤ μ x)
    (E : ∀ ℓ, (Fin ℓ ↪ Fin m) → X → Prop) (C : ℕ → ℝ)
    (hC : ∀ ℓ < R, 0 ≤ C ℓ)
    (hE : ∀ ℓ < R, ∀ e, hitMass μ (E ℓ e) ≤ C ℓ) :
    hitMass μ (fun x => ∃ ℓ < R, ∃ e, E ℓ e x) ≤
      ∑ ℓ ∈ range R, (m : ℝ) ^ ℓ * C ℓ := by
  calc
    _ ≤ hitMass μ (fun x => ∃ l : Fin R, ∃ e, E l e x) := by
      refine hitMass_mono hμ ?_
      rintro x ⟨l, hl, e, he⟩
      exact ⟨⟨l, hl⟩, e, he⟩
    _ ≤ ∑ l : Fin R, hitMass μ (fun x => ∃ e, E l e x) :=
      hitMass_union_le hμ (fun (l : Fin R) x => ∃ e, E l e x)
    _ ≤ ∑ l : Fin R, (m : ℝ) ^ (l : ℕ) * C l := by
      refine sum_le_sum fun l _ => ?_
      exact hitMass_embedding_union hμ (E l) (hC l l.isLt) (hE l l.isLt)
    _ = _ := Fin.sum_univ_eq_sum_range (fun l => (m : ℝ) ^ l * C l) R

/-- The injection formulation of at least R exceptional rows agrees with cardinality. -/
theorem atypical_rows_iff (A : Fin m → Prop) (R : ℕ) [DecidablePred A] :
    (∃ e : Fin R ↪ Fin m, ∀ j, A (e j)) ↔ R ≤ (univ.filter A).card := by
  conv_rhs => rw [← Fintype.card_subtype A, ← Fintype.card_fin R]
  constructor
  · rintro ⟨e, he⟩
    exact Fintype.card_le_of_injective (fun i => (⟨e i, he i⟩ : Subtype A))
      (fun i j h => e.injective (congrArg Subtype.val h))
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨⟨fun i => (f i).val, Subtype.val_injective.comp f.injective⟩,
      fun i => (f i).property⟩

/-- Either exhibit R exceptions or list all of them once each. -/
theorem split_atypical_rows (A : Fin m → Prop) (R : ℕ) :
    (∃ e : Fin R ↪ Fin m, ∀ j, A (e j)) ∨
      ∃ ℓ < R, ∃ e : Fin ℓ ↪ Fin m, ∀ i, A i ↔ i ∈ Set.range e := by
  by_cases h : R ≤ (univ.filter A).card
  · exact Or.inl ((atypical_rows_iff A R).mpr h)
  right
  rw [← Fintype.card_subtype A] at h
  let f := (Fintype.equivFin (Subtype A)).symm
  let e : Fin (Fintype.card (Subtype A)) ↪ Fin m :=
    ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective⟩
  refine ⟨_, lt_of_not_ge h, e, fun i => ?_⟩
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := f.surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j, rfl⟩
    exact (f j).property

/-- A single prescribed list of R positions costs at most p^R. -/
theorem hitMass_atypical_fixed (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (e : Fin R ↪ Fin m)
    (A : Fin m → X → Prop) (hA : ∀ i, hitMass wRow (A i) ≤ p) :
    hitMass (rowProduct wRow) (fun x => ∀ j, A (e j) (x (e j))) ≤ p ^ R := by
  have he : (univ.filter fun i => i ∈ Set.range e) = univ.map e := by
    ext i
    simp [Set.mem_range, mem_map]
  have h := hitMass_selected_rows hpos hsum (fun i => i ∈ Set.range e) A
    (fun i _ => hA i)
  rw [he, card_map, card_univ, Fintype.card_fin] at h
  refine (hitMass_mono (rowProduct_nonneg hpos) ?_).trans h
  rintro x hx i ⟨j, rfl⟩
  exact hx j

/-- Atypical rows are discarded only after bounding the event of R or more. -/
theorem hitMass_atypical_rows (R : ℕ) (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (hp : 0 ≤ p)
    (A : Fin m → X → Prop) (hA : ∀ i, hitMass wRow (A i) ≤ p) :
    hitMass (rowProduct wRow)
      (fun x => ∃ e : Fin R ↪ Fin m, ∀ j, A (e j) (x (e j))) ≤
      (m : ℝ) ^ R * p ^ R :=
  hitMass_embedding_union (rowProduct_nonneg hpos)
    (fun (e : Fin R ↪ Fin m) x => ∀ j, A (e j) (x (e j))) (pow_nonneg hp _)
    (fun e => hitMass_atypical_fixed hpos hsum e A hA)

/-- Ignore exactly the prescribed positions. Eligible graphs have uniform fraction at most σ. -/
theorem heavy_fixed (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (hu : 0 ≤ u) (e : Fin ℓ ↪ Fin m)
    (B : V → Prop) (H : Fin m → X → V → Prop)
    (hB : pr B ≤ σ)
    (hH : ∀ v, B v → ∀ i, i ∉ Set.range e →
      hitMass wRow (fun x => H i x v) ≤ u) :
    hitMass (rowProduct wRow)
      (fun x => ∃ v, B v ∧ ∀ i, i ∉ Set.range e → H i (x i) v) ≤
      Fintype.card V * σ * u ^ (m - ℓ) :=
  hitMass_choice_le (rowProduct_nonneg hpos) B
    (fun v x => ∀ i, i ∉ Set.range e → H i (x i) v)
    hB (pow_nonneg hu _) fun v hv =>
      hitMass_skip_rows hpos hsum hu e (fun i y => H i y v) (hH v hv)

/-- Sum over all sizes below R and all choices of the positions to be ignored. -/
theorem heavy_union (R : ℕ) (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (hu : 0 ≤ u)
    (B : V → Prop) (H : Fin m → X → V → Prop)
    (hB : pr B ≤ σ) (hH : ∀ v, B v → ∀ i, hitMass wRow (fun x => H i x v) ≤ u) :
    hitMass (rowProduct wRow)
      (fun x => ∃ ℓ < R, ∃ e : Fin ℓ ↪ Fin m,
        ∃ v, B v ∧ ∀ i, i ∉ Set.range e → H i (x i) v) ≤
      ∑ ℓ ∈ Finset.range R, (m : ℝ) ^ ℓ * (Fintype.card V * σ * u ^ (m - ℓ)) := by
  have hσ := (Smooth.pr_nonneg B).trans hB
  exact hitMass_exception_union R (rowProduct_nonneg hpos)
    (fun (ℓ : ℕ) (e : Fin ℓ ↪ Fin m) x =>
      ∃ v, B v ∧ ∀ i, i ∉ Set.range e → H i (x i) v)
    (fun ℓ => Fintype.card V * σ * u ^ (m - ℓ)) (fun _ _ => by positivity)
    (fun _ _ e => heavy_fixed hpos hsum hu e B H hB (fun v hv i _ => hH v hv i))

/-- Binary union bound on weighted masses. -/
theorem hitMass_or_le (hμ : ∀ x, 0 ≤ μ x) (P Q : X → Prop) :
    hitMass μ (fun x => P x ∨ Q x) ≤ hitMass μ P + hitMass μ Q := by
  unfold hitMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [flag, hp, hq]

/-- A single array estimate when the graph event is restricted on typical rows only. -/
theorem heavy_rows (R : ℕ) (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (A : Fin m → X → Prop) (B : V → Prop) (G : Fin m → X → V → Prop)
    (hA : ∀ i, hitMass wRow (A i) ≤ p) (hB : pr B ≤ σ)
    (hG : ∀ v, B v → ∀ i, hitMass wRow (fun x => ¬A i x ∧ G i x v) ≤ u) :
    hitMass (rowProduct wRow) (fun x => ∃ v, B v ∧ ∀ i, G i (x i) v) ≤
      (m : ℝ) ^ R * p ^ R +
      ∑ ℓ ∈ Finset.range R, (m : ℝ) ^ ℓ * (Fintype.card V * σ * u ^ (m - ℓ)) := by
  let E := fun x : Fin m → X => ∃ e : Fin R ↪ Fin m, ∀ j, A (e j) (x (e j))
  let H := fun i y v => ¬A i y ∧ G i y v
  let F := fun x : Fin m → X => ∃ ℓ < R, ∃ e : Fin ℓ ↪ Fin m,
    ∃ v, B v ∧ ∀ i, i ∉ Set.range e → H i (x i) v
  refine le_trans ?_ (add_le_add (hitMass_atypical_rows R hpos hsum hp A hA)
    (heavy_union R hpos hsum hu B H hB hG))
  refine le_trans ?_ (hitMass_or_le (rowProduct_nonneg hpos) E F)
  refine hitMass_mono (rowProduct_nonneg hpos) ?_
  rintro x ⟨v, hv, hx⟩
  rcases split_atypical_rows (fun i => A i (x i)) R with he | ⟨l, hl, e, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨l, hl, e, v, hv, fun i hi => ⟨fun ha => hi ((he i).mp ha), hx i⟩⟩

end JSS
