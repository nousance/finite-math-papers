module

public import FiniteMath.FiniteLaw.JSSMaskBase

@[expose] public section

/-!
# Greedy selection with arbitrary real weights

Given an injective encoding into a prime-field vector space, at most
q^s atoms can lie in the span of s rows. Count the ordered independent
tuples using the original mass of each atom. We do not normalize
the mass after restriction to a target.
-/

noncomputable section
namespace JSS

open Finset
open scoped Classical BigOperators

variable {X V : Type*} [Fintype X] [AddCommGroup V]
variable {q s : ℕ} [Fact q.Prime] [Module (ZMod q) V]
variable {row : X → V} {μ : X → ℝ} {M : ℝ}

/-- The injective encoding lets us count in the ambient vector space. -/
lemma mask_span_card (hinj : Function.Injective row) (t : Fin s → V) :
    #(univ.filter (fun x => row x ∈ Submodule.span (ZMod q) (Set.range t))) ≤ q ^ s := by
  rw [← Fintype.range_linearCombination]
  let L := Fintype.linearCombination (ZMod q) t
  let A := univ.filter (fun x => row x ∈ L.range)
  have h : A.image row ⊆ univ.image L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨c, mem_univ c, hc⟩
  have hc := (card_le_card h).trans card_image_le
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card] at hc
  exact hc

lemma mask_choices (hinj : Function.Injective row) (t : Fin s → V)
    (hM : ∀ x, μ x ≤ M) (hM0 : 0 ≤ M)
    (hsize : 2 * (q : ℝ) ^ s * M ≤ ∑ x, μ x) :
    (∑ x, μ x) / 2 ≤ hitMass μ (fun x => row x ∉ Submodule.span (ZMod q) (Set.range t)) := by
  let B := fun x => row x ∈ Submodule.span (ZMod q) (Set.range t)
  have hc : (∑ x, flag (B x)) ≤ (q : ℝ) ^ s := by
    rw [show (∑ x, flag (B x)) = ((univ.filter B).card : ℝ) by
      simp only [flag, sum_boole]]
    exact_mod_cast mask_span_card (q := q) hinj t
  have h : (∑ x, μ x) ≤ hitMass μ (fun x => ¬B x) + (q : ℝ) ^ s * M := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hc hM0) _)
    rw [hitMass, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hb : B x
    · simpa [flag, hb] using hM x
    · simp [flag, hb]
  change _ ≤ hitMass μ (fun x => ¬B x)
  linarith

/-- Total product mass of ordered independent tuples. At s=0 the sum is one. -/
theorem independent_mask_mass (hinj : Function.Injective row)
    (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ M) (hM0 : 0 ≤ M)
    (hsize : 2 * (q : ℝ) ^ s * M ≤ ∑ x, μ x) :
    ((∑ x, μ x) / 2) ^ s ≤
      ∑ t : Fin s → X, (∏ i, μ (t i)) * flag (LinearIndependent (ZMod q) (row ∘ t)) := by
  induction s with
  | zero => simp [flag]
  | succ s ih =>
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
    have hsize' : 2 * (q : ℝ) ^ s * M ≤ ∑ x, μ x :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (Nat.le_succ _)) (by norm_num)) hM0) hsize
    rw [pow_succ, ← (Fin.consEquiv fun _ : Fin (s+1) => X).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (ih hsize')
      (div_nonneg (sum_nonneg fun x _ => hμ x) (by norm_num))) ?_
    rw [sum_mul]
    apply sum_le_sum
    intro t _
    have hprod : 0 ≤ ∏ i, μ (t i) := prod_nonneg fun _ _ => hμ _
    by_cases ht : LinearIndependent (ZMod q) (row ∘ t)
    · rw [flag, ite_eq_left ht, mul_one]
      refine (mul_le_mul_of_nonneg_left
        (mask_choices (q := q) hinj (row ∘ t) hM hM0 hsize') hprod).trans ?_
      rw [hitMass, mul_sum]
      apply sum_le_sum
      intro x _
      have he : row ∘ (Fin.consEquiv (fun _ : Fin (s+1) => X) (x,t)) =
          Fin.cons (row x) (row ∘ t) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [Fin.prod_univ_succ, he]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← mul_assoc, mul_comm _ (μ x)]
      exact mul_le_mul_of_nonneg_left (Smooth.flag_mono fun hx => ht.finCons hx)
        (mul_nonneg (hμ x) hprod)
    · rw [flag, ite_eq_right ht, mul_zero, zero_mul]
      exact sum_nonneg fun _ _ =>
        mul_nonneg (prod_nonneg fun _ _ => hμ _) (Smooth.flag_nonneg _)

end JSS
