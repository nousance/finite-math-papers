module

public import Review.Tikhomirov.Prob
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Probabilities under `unifBox` are proportions of `𝒜`

The law `unifBox A` of `(X₁, …, X_n)` (TeX 548) lives on the product of the
subtypes `↥(A i)`. For an event that depends on the integer vector
`fun i => (X i : ℤ)` only,

`P{E(X)} · |𝒜| = |{x ∈ 𝒜 : E x}|`, `𝒜 = Fintype.piFinset A`

(`prob_unifBox_mul_card`). This is the rewriting "the definition of
`f_{𝒜,p,n}` allows to rewrite the above inequality as …" of TeX 635-642. It
holds for every family `A`, also when some `A i` is empty (both sides vanish).
-/

namespace Tikhomirov.Corollary43

open Finset

noncomputable section

/-- The weight `unifBox A` is the constant `1 / |𝒜|`. -/
theorem unifBox_eq {n : ℕ} (A : Fin n → Finset ℤ) (X : ∀ i, ↥(A i)) :
    unifBox A X = 1 / ((Fintype.piFinset A).card : ℝ) := by
  unfold unifBox piW unif
  rw [Fintype.card_piFinset, Nat.cast_prod, prod_div_distrib, prod_const_one]
  congr 1
  exact prod_congr rfl fun i _ => by rw [Fintype.card_coe]

/-- Summing over the outcomes of `unifBox A` is summing over `𝒜`. -/
theorem sum_box_eq_sum_piFinset {n : ℕ} (A : Fin n → Finset ℤ) (g : (Fin n → ℤ) → ℝ) :
    ∑ X : ∀ i, ↥(A i), g (fun i => (X i : ℤ)) = ∑ x ∈ Fintype.piFinset A, g x := by
  refine sum_bij' (fun X _ i => (X i : ℤ))
    (fun x hx i => ⟨x i, Fintype.mem_piFinset.mp hx i⟩) ?_ ?_ ?_ ?_ ?_
  · intro X _
    exact Fintype.mem_piFinset.mpr fun i => (X i).2
  · intro x _
    exact mem_univ _
  · intro X _
    rfl
  · intro x _
    rfl
  · intro X _
    rfl

open Classical in
/-- `P{E(X)} · |𝒜| = |{x ∈ 𝒜 : E x}|` for `X` with law `unifBox A` (TeX 635-642). -/
theorem prob_unifBox_mul_card {n : ℕ} (A : Fin n → Finset ℤ) (E : (Fin n → ℤ) → Prop) :
    prob (unifBox A) (fun X => E fun i => (X i : ℤ)) * ((Fintype.piFinset A).card : ℝ)
      = (((Fintype.piFinset A).filter E).card : ℝ) := by
  by_cases h0 : (Fintype.piFinset A).card = 0
  · have he : Fintype.piFinset A = ∅ := card_eq_zero.mp h0
    rw [he]
    simp
  · have hc : ((Fintype.piFinset A).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have h1 : prob (unifBox A) (fun X => E fun i => (X i : ℤ)) =
        1 / ((Fintype.piFinset A).card : ℝ) * ∑ X : ∀ i, ↥(A i), ind (E fun i => (X i : ℤ)) := by
      unfold prob
      rw [mul_sum]
      exact sum_congr rfl fun X _ => by rw [unifBox_eq]
    have h2 : ∑ x ∈ Fintype.piFinset A, ind (E x) = (((Fintype.piFinset A).filter E).card : ℝ) := by
      unfold ind
      exact sum_boole _ _
    rw [h1, sum_box_eq_sum_piFinset A fun x => ind (E x), h2, one_div, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hc, one_mul]

end

end Tikhomirov.Corollary43
