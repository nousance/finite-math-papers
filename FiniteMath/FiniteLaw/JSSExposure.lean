module

public import FiniteMath.FiniteLaw.JSSRows

@[expose] public section

/-!
# Exposing selected rows of a weighted array

Use two independent arrays, exchanging all rows outside the exposed set.
The number of eligible witnesses need only be bounded for exposed data
that extend to an array satisfying the event.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {X V : Type*} {m ℓ : ℕ}

private def spliceRows (e : Fin ℓ ↪ Fin m) (x y : Fin m → X) (i : Fin m) : X :=
  if i ∈ Set.range e then x i else y i

private lemma spliceRows_at (e : Fin ℓ ↪ Fin m) (x y : Fin m → X) (j : Fin ℓ) :
    spliceRows e x y (e j) = x (e j) :=
  ite_eq_left ⟨j, rfl⟩

private def exchangeRows (e : Fin ℓ ↪ Fin m) (p : (Fin m → X) × (Fin m → X)) :
    (Fin m → X) × (Fin m → X) :=
  (spliceRows e p.1 p.2, spliceRows e p.2 p.1)

private lemma exchangeRows_twice (e : Fin ℓ ↪ Fin m) (p : (Fin m → X) × (Fin m → X)) :
    exchangeRows e (exchangeRows e p) = p := by
  ext i <;> by_cases hi : i ∈ Set.range e <;> simp [exchangeRows, spliceRows, hi]

private def exchangeRowsEquiv (e : Fin ℓ ↪ Fin m) :
    (Fin m → X) × (Fin m → X) ≃ (Fin m → X) × (Fin m → X) where
  toFun := exchangeRows e
  invFun := exchangeRows e
  left_inv := exchangeRows_twice e
  right_inv := exchangeRows_twice e

private lemma spliceRows_product (w : X → ℝ) (e : Fin ℓ ↪ Fin m) (x y : Fin m → X) :
    rowProduct w (spliceRows e x y) * rowProduct w (spliceRows e y x) =
      rowProduct w x * rowProduct w y := by
  unfold rowProduct
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Set.range e <;> simp [spliceRows, hi, mul_comm]

variable [Fintype X] [Fintype V] {w : X → ℝ}

private lemma hitMass_splice (hsum : ∑ x, w x = 1) (e : Fin ℓ ↪ Fin m)
    (P : (Fin m → X) → Prop) :
    hitMass (rowProduct w) P =
      ∑ x, rowProduct w x * hitMass (rowProduct w) (fun y => P (spliceRows e x y)) := by
  let F : (Fin m → X) × (Fin m → X) → ℝ := fun p =>
    rowProduct w p.1 * rowProduct w p.2 * flag (P p.1)
  calc
    _ = ∑ p, F p := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      simp only [F, ← sum_mul, ← mul_sum, rowProduct_sum hsum, mul_one]
    _ = ∑ p, F (exchangeRowsEquiv e p) := ((exchangeRowsEquiv e).sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [hitMass, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      change rowProduct w (spliceRows e x y) * rowProduct w (spliceRows e y x) *
        flag (P (spliceRows e x y)) = _
      rw [spliceRows_product, mul_assoc]

/-- Expose the rows indexed by e and count the compatible witnesses.
The row probability bound is required only for light witnesses.
The witness count is required only on arrays satisfying P. -/
theorem hitMass_exposed_exists (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (e : Fin ℓ ↪ Fin m) (P : (Fin m → X) → Prop) (Light : V → Prop)
    (H : Fin m → X → V → Prop) (T : Fin m → X → Prop)
    {u σ : ℝ} (hu : 0 ≤ u) (hσ : 0 ≤ σ)
    (he : ∀ x, P x → ∃ v, Light v ∧ (∀ i, H i (x i) v) ∧
      (∀ i, i ∉ Set.range e → T i (x i)))
    (hrow : ∀ v, Light v → ∀ i, hitMass w (fun x => T i x ∧ H i x v) ≤ u)
    (hcount : ∀ x, P x → pr (fun v => ∀ j, H (e j) (x (e j)) v) ≤ σ) :
    hitMass (rowProduct w) P ≤ (Fintype.card V : ℝ) * σ * u ^ (m - ℓ) := by
  rw [hitMass_splice hsum e P]
  calc
    _ ≤ ∑ x : Fin m → X, rowProduct w x * ((Fintype.card V : ℝ) * σ * u ^ (m - ℓ)) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (rowProduct_nonneg hpos x)
      by_cases h : ∃ y, P (spliceRows e x y)
      · obtain ⟨y₀, hy₀⟩ := h
        let B := fun v => Light v ∧ ∀ j, H (e j) (x (e j)) v
        let A := fun v (y : Fin m → X) => ∀ i, i ∉ Set.range e → T i (y i) ∧ H i (y i) v
        have hB : pr B ≤ σ := by
          refine le_trans (Smooth.pr_mono (p := B) (q := fun v => ∀ j, H (e j) (x (e j)) v)
            fun _ hb => hb.2) ?_
          simpa only [spliceRows_at] using hcount _ hy₀
        have hA : ∀ v, B v → hitMass (rowProduct w) (A v) ≤ u ^ (m - ℓ) := by
          intro v hv
          exact hitMass_skip_rows hpos hsum hu e (fun i y => T i y ∧ H i y v)
            (fun i _ => hrow v hv.1 i)
        refine le_trans ?_ (hitMass_choice_le (rowProduct_nonneg hpos) B A hB (pow_nonneg hu _) hA)
        refine hitMass_mono (rowProduct_nonneg hpos) fun y hy => ?_
        obtain ⟨v, hv, hvH, hvT⟩ := he _ hy
        refine ⟨v, ⟨hv, fun j => ?_⟩, fun i hi => ?_⟩
        · simpa only [spliceRows_at] using hvH (e j)
        · simpa only [spliceRows, ite_eq_right hi] using And.intro (hvT i hi) (hvH i)
      · have hp := not_exists.mp h
        simp only [hitMass, flag, ite_eq_right (hp _), mul_zero, sum_const_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hσ) (pow_nonneg hu _)
    _ = _ := by rw [← sum_mul, rowProduct_sum hsum, one_mul]

end JSS
