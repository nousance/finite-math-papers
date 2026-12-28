module

public import Review.BlocksBudgetProof.Prefix

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Long groups in place of short ones -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

variable {ι : Type*} [Fintype ι]

/-- The first n trials after the renaming σ of the trials. -/
def shorten {n n' : ℕ} (h : n ≤ n') (σ : Equiv.Perm (Fin n')) {α : Type*} (x : Fin n' → α) : Fin n → α :=
  fun t => x (σ (Fin.castLE h t))

/-- A shortened group has the law of a short group. -/
theorem one_shorten {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {n n' : ℕ} (h : n ≤ n')
    (σ : Equiv.Perm (Fin n')) (g : (Fin n → ι) → ℝ) :
    ∑ x : Fin n' → ι, one μ x * g (shorten h σ x) = ∑ z : Fin n → ι, one μ z * g z := by
  have cont {n : ℕ} (x : Fin n → ι) : Continuous fun p : ι → ℝ => ∏ t, p (x t) := by fun_prop
  have int {n : ℕ} (f : (Fin n → ι) → ℝ) : ∑ x : Fin n → ι, one μ x * f x =
      ∫ p, ∑ x : Fin n → ι, (∏ t, p (x t)) * f x ∂μ := by
    rw [integral_finsetSum _ fun x _ => (hμ.integrable (cont x)).mul_const _]
    exact Finset.sum_congr rfl fun x _ => (integral_mul_const _ _).symm
  rw [int fun x => g (shorten h σ x), int g]
  refine integral_congr_ae (hμ.2.mono fun p hp => ?_)
  exact sub_marginal hp.2 (f := fun t => σ (Fin.castLE h t))
    (σ.injective.comp (Fin.castLE_injective h)) g

/-- Two lists with the same counts agree after a renaming of the trials. -/
theorem exists_rename {α : Type*} [DecidableEq α] {n : ℕ} {x y : Fin n → α}
    (h : ∀ a, (univ.filter fun t => x t = a).card = (univ.filter fun t => y t = a).card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ t, x (τ t) = y t := by
  have e (a : α) : Nonempty ({t // y t = a} ≃ {t // x t = a}) := by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_subtype, Fintype.card_subtype, h a]
  exact ⟨Equiv.ofFiberEquiv fun a => (e a).some, fun t => Equiv.ofFiberEquiv_map _ t⟩

theorem shorten_alike {R : Kind ι} (hR : R = lost ∨ R = pooled) {B : Finset ι} {n' : ℕ}
    {x y : Fin n' → ι} (hxy : R B n' x y) :
    ∃ τ : Equiv.Perm (Fin n'), ∀ {n : ℕ} (h : n ≤ n') (σ), R B n (shorten h (τ * σ) x) (shorten h σ y) := by
  rcases hR with rfl | rfl
  · obtain ⟨ρ, out, c⟩ := hxy
    obtain ⟨τ, hτ⟩ := exists_rename (x := x) (y := fun t => ρ (y t)) fun a => by
      have := c (ρ.symm a)
      rw [Equiv.apply_symm_apply] at this
      unfold count at this
      convert this using 2
      · ext t; simp [Equiv.eq_symm_apply]
    refine ⟨τ, fun h σ => ⟨ρ, out, fun i => ?_⟩⟩
    unfold count
    congr 1
    refine Finset.filter_congr fun t _ => ?_
    simp only [shorten, Equiv.Perm.mul_apply, hτ]
    exact ρ.injective.eq_iff
  · obtain ⟨τ, hτ⟩ := exists_rename (x := fun t => merged B (x t)) (y := fun t => merged B (y t)) fun a => by
      have := merged_count hxy a
      unfold count at this
      convert this
    refine ⟨τ, fun h σ i hi => ?_⟩
    unfold count
    congr 1
    refine Finset.filter_congr fun t _ => ?_
    have k := hτ (σ (Fin.castLE h t))
    simp only [shorten, Equiv.Perm.mul_apply]
    constructor
    · intro e
      rw [e, merged_out hi] at k
      by_contra no
      by_cases m : y (σ (Fin.castLE h t)) ∈ B
      · rw [merged_in m] at k; simp at k
      · rw [merged_out m] at k
        exact no (congrArg Subtype.val (Option.some.inj k)).symm
    · intro e
      rw [e, merged_out hi] at k
      by_contra no
      by_cases m : x (τ (σ (Fin.castLE h t))) ∈ B
      · rw [merged_in m] at k; simp at k
      · rw [merged_out m] at k
        exact no (congrArg Subtype.val (Option.some.inj k))

end Budget
end ChangingBlocks
