module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Counting surjections by Stirling numbers

Group the maps from t labels to a labels by their images. This gives the
same triangular system as the expansion of a^t in falling factorials. The proofs are those of
`Review.ExpansionRectProof.Surjections` in the expansion topic.
-/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

def onto (t a : ℕ) : ℕ := (univ.filter fun f : Fin t → Fin a => Function.Surjective f).card

theorem card_image_eq (t a : ℕ) (J : Finset (Fin a)) :
    (univ.filter fun f : Fin t → Fin a => univ.image f = J).card = onto t J.card := by
  let e : Fin J.card ↪o Fin a := J.orderEmbOfFin rfl
  have hr (j : Fin a) : j ∈ J ↔ ∃ i, e i = j := by
    rw [← Set.mem_range, range_orderEmbOfFin, mem_coe]
  symm
  refine card_bij (fun f _ => e ∘ f) ?_ ?_ ?_
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext j
    rw [hr, mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨l, rfl⟩ := (mem_filter.mp hf).2 i
      exact ⟨l, mem_univ _, rfl⟩
  · exact fun f _ g _ h => funext fun i => e.injective (congrFun h i)
  · intro f hf
    have hf' := (mem_filter.mp hf).2
    have hm (i) : ∃ j, e j = f i := (hr _).mp (hf' ▸ mem_image_of_mem f (mem_univ i))
    choose g hg using hm
    refine ⟨g, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩, funext hg⟩
    have hj : e j ∈ univ.image f := hf' ▸ (hr _).mpr ⟨j, rfl⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hj
    exact ⟨i, e.injective ((hg i).trans hi)⟩

theorem pow_eq_onto (t a : ℕ) : a^t = ∑ j ∈ range (a+1), a.choose j * onto t j := by
  have h₁ : a^t = ∑ J : Finset (Fin a), onto t J.card := by
    calc a^t = (univ : Finset (Fin t → Fin a)).card := by simp
      _ = ∑ J : Finset (Fin a), (univ.filter fun f : Fin t → Fin a => univ.image f = J).card :=
        card_eq_sum_card_fiberwise fun f _ => mem_univ (univ.image f)
      _ = _ := sum_congr rfl fun J _ => card_image_eq t a J
  rw [h₁, ← powerset_univ, sum_powerset_apply_card (fun j => onto t j) (x := (univ : Finset (Fin a))),
    card_univ, Fintype.card_fin]
  exact sum_congr rfl fun j _ => smul_eq_mul ..

theorem pow_eq_stirling (t a : ℕ) :
    a^t = ∑ j ∈ range (a+1), a.choose j * (j.factorial * Nat.stirlingSecond t j) := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  have h (j : ℕ) : Nat.stirlingSecond t j * a.descFactorial j =
      a.choose j * (j.factorial * Nat.stirlingSecond t j) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  simp only [h]
  rcases le_total (t+1) (a+1) with hl | hl
  · refine sum_subset (range_mono hl) fun j _ hj => ?_
    rw [Nat.stirlingSecond_eq_zero_of_lt (by simpa using hj), mul_zero, mul_zero]
  · symm
    refine sum_subset (range_mono hl) fun j _ hj => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj), zero_mul]

theorem onto_eq (t a : ℕ) : onto t a = a.factorial * Nat.stirlingSecond t a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have h := (pow_eq_onto t a).symm.trans (pow_eq_stirling t a)
    rw [sum_range_succ, sum_range_succ, Nat.choose_self, one_mul, one_mul,
      sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]] at h
    exact Nat.add_left_cancel h

/-- Choose a missed label and map to the remaining ones. -/
theorem missed_le (t a : ℕ) (ha : 1 ≤ a) :
    ((univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f).card : ℝ) / a^t ≤
      a * (1 - 1/a)^t := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hc : (univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f).card ≤ a * (a-1)^t := by
    have hsub : (univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f) ⊆
        univ.biUnion fun j : Fin a => Fintype.piFinset fun _ : Fin t => univ.erase j := by
      intro f hf
      have := (mem_filter.mp hf).2
      unfold Function.Surjective at this
      push Not at this
      obtain ⟨j, hj⟩ := this
      exact mem_biUnion.mpr ⟨j, mem_univ _, Fintype.mem_piFinset.mpr fun i =>
        mem_erase.mpr ⟨hj i, mem_univ _⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans_eq ?_)
    simp [Fintype.card_piFinset, card_erase_of_mem]
  rw [one_sub_div hp.ne', div_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc _ ≤ ((a * (a-1)^t : ℕ) : ℝ) := by exact_mod_cast hc
    _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha, Nat.cast_one]

theorem onto_le (t a : ℕ) : onto t a ≤ a^t := by
  refine (card_filter_le _ _).trans ?_
  simp

/-- The occupancy bound. -/
theorem onto_ge (t a : ℕ) (ha : 1 ≤ a) : (1 - a * (1 - 1/a : ℝ)^t) * a^t ≤ onto t a := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have h := missed_le t a ha
  rw [div_le_iff₀ (by positivity)] at h
  have e := card_filter_add_card_filter_not (s := (univ : Finset (Fin t → Fin a)))
    (fun f => Function.Surjective f)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at e
  have e' : (onto t a : ℝ) + (univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f).card =
      a^t := by exact_mod_cast e
  linarith

end CorankLow
