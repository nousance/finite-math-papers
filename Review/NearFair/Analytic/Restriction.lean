module

public import Review.Tikhomirov.Prob
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Restricting an admissible product to a large coordinate subfamily

This proves the admissibility step of Lemma A in the near-fair note.
An injection selects the surviving coordinates and puts the split factors
first. A selected product in more than half the original dimension has
cardinality at most `(K^2*N)^m`. The stronger original bound `a ≤ n*N/2`
gives the strict coordinate bound required in the smaller dimension.

The construction of the injection and its size is separate from this
theorem: its exact obligations are the two type-preservation implications
below. In particular, admissibility is not taken as an additional
assumption after restriction.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset

noncomputable section

/-- Every factor of an admissible box has at least `N` elements. -/
theorem admissible_card_ge {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) (i : Fin n) : N ≤ (A i).card := by
  by_cases hi : δ * n < (i : ℝ) + 1
  · have h := (hA.interval i hi).2
    omega
  · have h := (hA.twoIntervals i (le_of_not_gt hi)).2.1
    omega

/-- A product of factors at least one decreases upon deleting coordinates. -/
theorem prod_comp_embedding_le {m n : ℕ} (e : Fin m ↪ Fin n)
    (f : Fin n → ℝ) (hf : ∀ i, 1 ≤ f i) :
    (∏ i : Fin m, f (e i)) ≤ ∏ i : Fin n, f i := by
  classical
  calc (∏ i : Fin m, f (e i))
      = ∏ i ∈ Finset.univ.image e, f i := by
        rw [Finset.prod_image]
        intro i _ j _ h
        exact e.injective h
    _ ≤ ∏ i : Fin n, f i :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun i _ => le_trans zero_le_one (hf i)) (fun i _ _ => hf i)

/-- The product bound needed after retaining at least half the coordinates.
This divides all factor sizes by `N`, so deleting factors cannot increase
the normalized product. -/
theorem admissible_restriction_card {N n m : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (e : Fin m ↪ Fin n) (hnm : n ≤ 2 * m) :
    (∏ i : Fin m, ((A (e i)).card : ℝ)) ≤ (K ^ 2 * N) ^ m := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  let f : Fin n → ℝ := fun i => ((A i).card : ℝ) / N
  have hf : ∀ i, 1 ≤ f i := by
    intro i
    dsimp [f]
    apply (le_div_iff₀ hNpos).2
    rw [one_mul]
    exact_mod_cast admissible_card_ge hA i
  have hfull : (∏ i : Fin n, f i) ≤ K ^ n := by
    dsimp [f]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply (div_le_iff₀ (pow_pos hNpos n)).2
    simpa only [mul_pow] using hA.card_le
  have hpowers : K ^ n ≤ (K ^ 2) ^ m := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hK hnm
  have hsub := (prod_comp_embedding_le e f hf).trans (hfull.trans hpowers)
  dsimp [f] at hsub
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsub
  have h := (div_le_iff₀ (pow_pos hNpos m)).1 hsub
  simpa only [mul_pow] using h

/-- The selected factors satisfy Tikhomirov's exact admissibility predicate
in the new dimension. In particular the last inequality is strict. -/
theorem admissible_restrict {N n m : ℕ} {K δ δ' : ℝ}
    {A : Fin n → Finset ℤ} (hA : Admissible N n K δ A)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (e : Fin m ↪ Fin n) (hnm : n < 2 * m)
    (hinterval : ∀ i : Fin m, δ' * m < (i : ℝ) + 1 →
      δ * n < (e i : ℝ) + 1)
    (hsplit : ∀ i : Fin m, (i : ℝ) + 1 ≤ δ' * m →
      (e i : ℝ) + 1 ≤ δ * n)
    (hmax : ∀ i : Fin n, ∀ a ∈ A i, (a : ℝ) ≤ (n : ℝ) * N / 2) :
    Admissible N m (K ^ 2) δ' (fun i => A (e i)) := by
  refine ⟨?_, ?_, ?_, admissible_restriction_card hA hN hK e hnm.le, ?_⟩
  · intro i a ha
    exact hA.symm (e i) a ha
  · intro i hi
    exact hA.interval (e i) (hinterval i hi)
  · intro i hi
    exact hA.twoIntervals (e i) (hsplit i hi)
  · intro i a ha
    have hnmr : (n : ℝ) < 2 * m := by exact_mod_cast hnm
    have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have ham := hmax (e i) a ha
    have hbound : (a : ℝ) < (m : ℝ) * N := by nlinarith
    exact_mod_cast hbound

end

end FiniteMath.NearFair.Analytic
