module

public import Review.ExpansionProof.LinkTopUniform

@[expose] public section

/-! # The strict family with one triple

The highest degree of the strict family comes from exactly one triple
and k−2 pairs, with any leftover labels singleton blocks. This identifies
the term as a set of labelled spaces as well as a coefficient.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Filter Topology Expansion Expansion.Sixth.Triples
open scoped Classical

variable {m k t : ℕ} {p : ℝ}

theorem active_next_iff (C : Core.SignedCopy m t) (hd : t + k = m) (hk : 2 ≤ k) :
    (active C.space).card = 2*k-1 ↔
      ∃ j, C.size j = 3 ∧ ∀ l, l ≠ j → C.size l ≤ 2 := by
  let S := nonsingletons C
  have hs : (active C.space).card = S.card + k := by
    have h := sum_add_sum_compl S C.size
    have h₁ : ∑ j ∈ Sᶜ, C.size j = Sᶜ.card * 1 :=
      sum_const_nat fun j hj => size_of_singleton C j (mem_compl.mp hj)
    have h₂ : S.card ≤ t := by simpa using card_le_univ S
    rw [h₁, card_compl, Fintype.card_fin, mul_one, sum_size] at h
    rw [card_active]
    change ∑ i ∈ S, C.size i = _
    omega
  have he : (active C.space).card = 2*k-1 ↔ ∑ j ∈ S, C.size j = 2*S.card + 1 := by
    rw [← show (active C.space).card = ∑ j ∈ S, C.size j from card_active C]
    omega
  have hw {j : Fin t} (hj : j ∈ S) :
      ∑ l ∈ S, (2 + if l = j then 1 else 0) = 2*S.card + 1 := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    simp [hj]
  rw [he]
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ S, 2 < C.size j := by
      by_contra! hle
      have hc : ∑ l ∈ S, C.size l ≤ ∑ _ ∈ S, 2 := sum_le_sum hle
      rw [h, sum_const, smul_eq_mul] at hc
      omega
    have hle (l) (hl : l ∈ S) : 2 + (if l = j then 1 else 0) ≤ C.size l := by
      by_cases h : l = j
      · subst l
        simpa using Nat.succ_le_of_lt hj'
      · simpa [h] using (mem_nonsingletons C l).mp hl
    have heq := (sum_eq_sum_iff_of_le hle).mp ((hw hj).trans h.symm)
    refine ⟨j, by simpa using (heq j hj).symm, fun l hl => ?_⟩
    by_cases hm : l ∈ S
    · rw [← heq l hm, ite_eq_right hl]
    · rw [size_of_singleton C l hm]
      decide
  · rintro ⟨j, hj, hj'⟩
    have hm : j ∈ S := (mem_nonsingletons C j).mpr (by omega)
    rw [← hw hm]
    refine sum_congr rfl fun l hl => ?_
    by_cases h : l = j
    · simp [h, hj]
    · rw [ite_eq_right h, add_zero]
      exact le_antisymm (hj' l h) ((mem_nonsingletons C l).mp hl)

theorem lazyRest_next_eq (m : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (hp' : p ≤ 1/32) :
    (lazyRest m k p).filter (fun V => (active V).card = 2*k-1) =
      (Partition.family m k).filter (fun V => (active V).card = 2*k-1) := by
  rw [lazyRest_eq m k hp hp', filter_filter]
  exact filter_congr fun _ _ => and_iff_right_of_imp (by omega)

/-- The number of strict systems with one triple, obtained by choosing
the active labels and applying the marked-deletion count. -/
theorem card_lazyRest_next (m : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (hp' : p ≤ 1/32) :
    3 * (k-2).factorial *
      ((lazyRest m k p).filter (fun V => (active V).card = 2*k-1)).card =
      2 * m.descFactorial (2*k-1) := by
  rw [lazyRest_next_eq m hk hp hp', card_family_support, Nat.descFactorial_eq_factorial_mul_choose,
    mul_comm (m.choose _), ← mul_assoc, aCoeff_next hk, mul_assoc]

theorem lazyRest_next_limit (hk : 2 ≤ k) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ =>
      (((lazyRest m k p).filter (fun V => (active V).card = 2*k-1)).card : ℝ) /
        (m : ℝ)^(2*k-1)) atTop (𝓝 (2 / (3 * ((k-2).factorial : ℝ)))) := by
  have h := (support_sum_sharp hk).sub
    (Partition.lower_sum (le_refl (2*k-1)) (Partition.aCoeff k))
  rw [sub_zero] at h
  refine h.congr' (.of_forall fun m => ?_)
  dsimp only
  have hsum := sum_range_succ (fun s => m.choose s * Partition.aCoeff k s) (2*k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ 2*k by omega)] at hsum
  rw [lazyRest_next_eq m hk hp hp', card_family_support, hsum, Nat.cast_add,
    add_div, add_sub_cancel_left]

/-- Among fair maximizers that miss lazy equality, the fraction with
exactly one triple tends to one. -/
theorem lazyRest_next_ratio (hk : 2 ≤ k) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ =>
      (((lazyRest m k p).filter (fun V => (active V).card = 2*k-1)).card : ℝ) /
        (lazyRest m k p).card) atTop (𝓝 1) := by
  have hn : 2 / (3 * ((k-2).factorial : ℝ)) ≠ 0 := by positivity
  have h := (lazyRest_next_limit hk hp hp').div (lazyRest_sharp_limit hk hp hp') hn
  rw [div_self hn] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (by positivity : (m : ℝ)^(2*k-1) ≠ 0) _ _

end FiniteMath.Boundary.Links
end
