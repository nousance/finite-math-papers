module

public import Review.ExpansionProof.LinkKer
public import Review.ExpansionProof.LinkTopCount
public import Review.ExpansionProof.LinkTopDefs

@[expose] public section

/-! # Equality in the lazy bound gives the leading fair count

At any positive parameter up to 1/32 the equality family is exactly the
top support term. The other terms have one lower degree. A single triple
among pairs determines their leading coefficient.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Filter Topology Expansion
open scoped Classical

variable {m k : ℕ} {p : ℝ}

theorem lazyTop_eq (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    lazyTop m k p = (Partition.family m k).filter (fun V => (active V).card = 2*k) :=
  filter_congr fun _ hV => lazy_equality_iff hV hp hp'

theorem lazyRest_eq (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    lazyRest m k p = (Partition.family m k).filter (fun V => (active V).card ≠ 2*k) :=
  filter_congr fun _ hV => not_congr (lazy_equality_iff hV hp hp')

theorem lazyRest_strict (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    lazyRest m k p =
      (Partition.family m k).filter (fun V => (1-4*p+6*p^2)^k < actual (1-2*p) p p V) := by
  refine filter_congr fun V hV => ?_
  exact (ne_comm.trans (lt_iff_le_and_ne.trans
    (and_iff_right (lazy_lower hV hp.le hp'))).symm)

/-- The exact number of equality systems on m labels, also valid if
there are fewer than 2k labels and in the zero-defect case. -/
theorem card_lazyTop (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    (lazyTop m k p).card * k.factorial = m.descFactorial (2*k) := by
  rw [lazyTop_eq m k hp hp', card_max_support]

theorem card_lazyRest (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    (lazyRest m k p).card = ∑ s ∈ range (2*k), m.choose s * Partition.aCoeff k s := by
  rw [lazyRest_eq m k hp hp', card_below_max]

theorem lazyRest_empty (m : ℕ) (hk : k ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/32) :
    lazyRest m k p = ∅ := by
  rw [← card_eq_zero, card_lazyRest m k hp hp', support_sum_zero hk]

theorem lazyRest_bound (k : ℕ) (hm : 0 < m) (hp : 0 < p) (hp' : p ≤ 1/32) :
    (lazyRest m k p).card ≤ (∑ s ∈ range (2*k), Partition.aCoeff k s) * m^(2*k-1) := by
  rw [card_lazyRest m k hp hp']
  exact support_sum_bound m k hm

theorem lazyRest_limit (k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ => ((lazyRest m k p).card : ℝ) / (m : ℝ)^(2*k))
      atTop (𝓝 0) := by
  simp_rw [card_lazyRest _ _ hp hp']
  exact Partition.lower_sum le_rfl _

theorem lazyTop_limit (k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ => ((lazyTop m k p).card : ℝ) / (m : ℝ)^(2*k))
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have h := (family_limit k).sub (lazyRest_limit k hp hp')
  rw [sub_zero] at h
  refine h.congr' (.of_forall fun m => ?_)
  rw [← card_lazyTop_add_lazyRest m k p, Nat.cast_add, add_div, add_sub_cancel_right]

/-- The first lower degree is attained precisely for k at least two. -/
theorem lazyRest_sharp_limit (hk : 2 ≤ k) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ => ((lazyRest m k p).card : ℝ) / (m : ℝ)^(2*k-1))
      atTop (𝓝 (2 / (3 * ((k-2).factorial : ℝ)))) := by
  simp_rw [card_lazyRest _ _ hp hp']
  exact support_sum_sharp hk

theorem lazyTop_ratio (k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ => ((lazyTop m k p).card : ℝ) / (Partition.family m k).card)
      atTop (𝓝 1) := by
  have hn : 1 / (k.factorial : ℝ) ≠ 0 := by positivity
  have h := (lazyTop_limit k hp hp').div (family_limit k) hn
  rw [div_self hn] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (by positivity : (m : ℝ)^(2*k) ≠ 0) _ _

private theorem ratio_const (hk : 2 ≤ k) :
    2 / (3 * ((k-2).factorial : ℝ)) / (1 / (k.factorial : ℝ)) =
      2 * k * ((k : ℝ)-1) / 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The exact first correction to the proportion of fair maximizers
giving equality. The expression also vanishes for defects zero and one. -/
theorem lazyRest_sharp_ratio (k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ => (m : ℝ) * (lazyRest m k p).card / (Partition.family m k).card)
      atTop (𝓝 (2 * k * ((k : ℝ)-1) / 3)) := by
  by_cases hk : 2 ≤ k
  · have h := (lazyRest_sharp_limit hk hp hp').div (family_limit k) (by positivity)
    rw [ratio_const hk] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.div_apply]
    rw [show (m : ℝ)^(2*k) = m^(2*k-1) * m by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
  · have hsmall : k ≤ 1 := by omega
    simp_rw [lazyRest_empty _ hsmall hp hp']
    interval_cases k <;> norm_num

end FiniteMath.Boundary.Links
end
