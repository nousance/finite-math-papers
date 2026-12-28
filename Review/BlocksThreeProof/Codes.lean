module

public import Review.BlocksErrorProof.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Three slots, blocks of two, two trials: the entries of the reports -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

/-- Half the sum of absolute differences over the values of a report. -/
theorem distance_code {ι κ : Type*} [Fintype ι] [Fintype κ] {μ ν : Measure (ι → ℝ)}
    (hμ : isLaw μ) (hν : isLaw ν) {R : Kind ι} {B : Finset ι} {n : ℕ} (c : (Fin n → ι) → κ)
    (hc : ∀ x y, R B n x y ↔ c x = c y) :
    2 * distance R B n μ ν = ∑ k, |∑ x with c x = k, moment μ ν (count x)| := by
  set v : κ → ℝ := fun k => ∑ x with c x = k, moment μ ν (count x) with hv
  have zero : ∑ k, v k = 0 := by
    rw [← sum_moment hμ hν n]
    exact Finset.sum_fiberwise _ _ _
  have ev : ∀ S : Finset κ, ∑ x : Fin n → ι with c x ∈ S, moment μ ν (count x) = ∑ k ∈ S, v k := by
    intro S
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := S) fun x hx => (Finset.mem_filter.mp hx).2]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
  refine le_antisymm ?_ ?_
  · suffices distance R B n μ ν ≤ (∑ k, |v k|) / 2 by linarith
    refine distance_le (by positivity) fun E hE => ?_
    rw [eventChance_sub hμ hν]
    have e : E = univ.filter fun x => c x ∈ E.image c := by
      ext x
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, h⟩ => (hE y x ((hc y x).mpr h)).mp hy⟩
    rw [e, ev]
    have h1 := Finset.abs_sum_le_sum_abs v (E.image c)
    have h2 := Finset.abs_sum_le_sum_abs v (E.image c)ᶜ
    have h3 := Finset.sum_add_sum_compl (E.image c) v
    have h4 := Finset.sum_add_sum_compl (E.image c) fun k => |v k|
    rw [show ∑ k ∈ (E.image c)ᶜ, v k = -∑ k ∈ E.image c, v k by linarith, abs_neg] at h2
    linarith
  · let S : Finset κ := univ.filter fun k => 0 ≤ v k
    have r : readable R B (univ.filter fun x => c x ∈ S) := fun x y h => by
      simp only [Finset.mem_filter, mem_univ, true_and, (hc x y).mp h]
    have h := le_distance (μ := μ) (ν := ν) r
    rw [eventChance_sub hμ hν, ev] at h
    have h3 := Finset.sum_add_sum_compl S v
    have h4 := Finset.sum_add_sum_compl S fun k => |v k|
    have p1 : ∑ k ∈ S, |v k| = ∑ k ∈ S, v k :=
      Finset.sum_congr rfl fun k hk => abs_of_nonneg (Finset.mem_filter.mp hk).2
    have p2 : ∑ k ∈ Sᶜ, |v k| = -∑ k ∈ Sᶜ, v k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => abs_of_neg ?_
      simpa [S] using hk
    linarith [le_abs_self (∑ k ∈ S, v k)]

/-- Counts of two trials. -/
theorem count_two (x : Fin 2 → Fin 3) (i : Fin 3) :
    count x i = (if x 0 = i then 1 else 0) + if x 1 = i then 1 else 0 := by
  unfold count
  rw [Finset.card_filter, Fin.sum_univ_two]
  congr

/-- The report with slot i outside: lost labels. -/
def lostCode (i : Fin 3) (x : Fin 2 → Fin 3) : Fin 4 :=
  if x 0 = i ∧ x 1 = i then 0 else if x 0 = i ∨ x 1 = i then 1 else if x 0 = x 1 then 2 else 3

/-- The report with slot i outside: pooled block. -/
def poolCode (i : Fin 3) (x : Fin 2 → Fin 3) : Fin 3 :=
  if x 0 = i ∧ x 1 = i then 0 else if x 0 = i ∨ x 1 = i then 1 else 2

/-- Counts of two trials, written for computation. -/
def cnt (a b i : Fin 3) : ℕ := (if a = i then 1 else 0) + if b = i then 1 else 0

theorem lost_table : ∀ i a b c d : Fin 3,
    ((∃ σ : Equiv.Perm (Fin 3), σ i = i ∧ ∀ k, cnt a b (σ k) = cnt c d k) ↔
      lostCode i ![a, b] = lostCode i ![c, d]) := by decide +kernel

theorem pool_table : ∀ i a b c d : Fin 3,
    (cnt a b i = cnt c d i ↔ poolCode i ![a, b] = poolCode i ![c, d]) := by decide +kernel

theorem pair_eta (x : Fin 2 → Fin 3) : x = ![x 0, x 1] := by
  funext j; fin_cases j <;> rfl

theorem lost_code (i : Fin 3) (x y : Fin 2 → Fin 3) :
    lost {i}ᶜ 2 x y ↔ lostCode i x = lostCode i y := by
  have h := lost_table i (x 0) (x 1) (y 0) (y 1)
  rw [← pair_eta, ← pair_eta] at h
  rw [← h]
  unfold lost cnt
  simp only [count_two, Finset.mem_compl, Finset.mem_singleton, not_not, forall_eq]

theorem pool_code (i : Fin 3) (x y : Fin 2 → Fin 3) :
    pooled {i}ᶜ 2 x y ↔ poolCode i x = poolCode i y := by
  have h := pool_table i (x 0) (x 1) (y 0) (y 1)
  rw [← pair_eta, ← pair_eta] at h
  rw [← h]
  unfold pooled cnt
  simp only [count_two, Finset.mem_compl, Finset.mem_singleton, not_not, forall_eq]

theorem sum_pairs (F : (Fin 2 → Fin 3) → ℝ) : ∑ x, F x = ∑ a, ∑ b, F ![a, b] := by
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

variable {μ ν : Measure (Fin 3 → ℝ)}

/-- Difference of the probabilities of the results a, b. -/
def two (μ ν : Measure (Fin 3 → ℝ)) (a b : Fin 3) : ℝ := moment μ ν (count ![a, b])

theorem two_symm (a b : Fin 3) : two μ ν a b = two μ ν b a := by
  unfold two
  congr 1
  funext i
  rw [count_two, count_two]
  exact Nat.add_comm _ _

/-- The four entries with slot i outside, from the six numbers. -/
theorem lost_value (hμ : isLaw μ) (hν : isLaw ν) (i : Fin 3) :
    2 * distance lost {i}ᶜ 2 μ ν = ∑ k : Fin 4, |∑ a, ∑ b,
      if lostCode i ![a, b] = k then two μ ν a b else 0| := by
  rw [distance_code hμ hν (lostCode i) (lost_code i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter, sum_pairs]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr

theorem pool_value (hμ : isLaw μ) (hν : isLaw ν) (i : Fin 3) :
    2 * distance pooled {i}ᶜ 2 μ ν = ∑ k : Fin 3, |∑ a, ∑ b,
      if poolCode i ![a, b] = k then two μ ν a b else 0| := by
  rw [distance_code hμ hν (poolCode i) (pool_code i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter, sum_pairs]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr

theorem full_value (hμ : isLaw μ) (hν : isLaw ν) :
    2 * labelled 2 μ ν = ∑ a, ∑ b, |two μ ν a b| := by
  rw [labelled_total hμ hν]
  exact sum_pairs _

theorem two_zero (hμ : isLaw μ) (hν : isLaw ν) : ∑ a, ∑ b, two μ ν a b = 0 := by
  rw [← sum_moment hμ hν 2]
  exact (sum_pairs fun x => moment μ ν (count x)).symm

theorem lost_out (i : Fin 3) (t : Fin 3 → Fin 3 → ℝ) (sym : ∀ a b, t a b = t b a) (j k : Fin 3)
    (h : (i, j, k) ∈ ({(0, 1, 2), (1, 0, 2), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3))) :
    ∑ c : Fin 4, |∑ a, ∑ b, if lostCode i ![a, b] = c then t a b else 0| =
      |t i i| + |2 * t i j + 2 * t i k| + |t j j + t k k| + |t j k + t j k| := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Fin.sum_univ_three, Fin.sum_univ_four, lostCode, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    simp only [sym 1 0, sym 2 0, sym 2 1]
    simp
    ring_nf

theorem pool_out (i : Fin 3) (t : Fin 3 → Fin 3 → ℝ) (sym : ∀ a b, t a b = t b a) (j k : Fin 3)
    (h : (i, j, k) ∈ ({(0, 1, 2), (1, 0, 2), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3))) :
    ∑ c : Fin 3, |∑ a, ∑ b, if poolCode i ![a, b] = c then t a b else 0| =
      |t i i| + |2 * t i j + 2 * t i k| + |t j j + t k k + 2 * t j k| := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Fin.sum_univ_three, poolCode, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    simp only [sym 1 0, sym 2 0, sym 2 1]
    simp
    ring_nf

end ChangingBlocks
