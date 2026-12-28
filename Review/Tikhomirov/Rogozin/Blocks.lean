module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Greedy blocks

Weights `wgt i ≤ τ` on a finite set `S` can be grouped greedily into `m` blocks
of total weight at least `L` each, so that the total weight of `S` is at most
`(m + 1) (L + τ)` (`exists_blocks`).
-/

namespace Tikhomirov.Rogozin

open Finset

/-- Greedy grouping, with blocks labelled by natural numbers: the blocks
`0, …, m - 1` are full (weight `≥ L`), the block `m` is open (weight `< L`). -/
theorem exists_blocks_nat {ι : Type*} [DecidableEq ι] (wgt : ι → ℝ) {τ L : ℝ} (hL : 0 < L)
    (S : Finset ι) (hw : ∀ i ∈ S, wgt i ≤ τ) :
    ∃ (m : ℕ) (blk : ι → ℕ), (∀ i ∈ S, blk i ≤ m)
      ∧ (∀ k, k < m → L ≤ ∑ i ∈ S, if blk i = k then wgt i else 0)
      ∧ (∑ i ∈ S, (if blk i = m then wgt i else 0)) < L
      ∧ ∑ i ∈ S, wgt i ≤ (m : ℝ) * (L + τ) + ∑ i ∈ S, (if blk i = m then wgt i else 0) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, by simp, by simp, by simpa using hL, by simp⟩
  | insert j S hj ih =>
    obtain ⟨m, blk, h1, h2, h3, h4⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
    have hwj := hw j (Finset.mem_insert_self j S)
    have hstep : ∀ k, ∑ i ∈ insert j S, (if Function.update blk j m i = k then wgt i else 0)
        = (if m = k then wgt j else 0) + ∑ i ∈ S, (if blk i = k then wgt i else 0) := by
      intro k
      rw [Finset.sum_insert hj, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hij]
    have hupd : ∀ i ∈ insert j S, Function.update blk j m i ≤ m := by
      intro i hi
      rcases Finset.mem_insert.mp hi with hij | hi'
      · rw [hij, Function.update_self]
      · have hij : i ≠ j := fun h => hj (h ▸ hi')
        rw [Function.update_of_ne hij]
        exact h1 i hi'
    by_cases hcase : wgt j + ∑ i ∈ S, (if blk i = m then wgt i else 0) < L
    · refine ⟨m, Function.update blk j m, hupd, ?_, ?_, ?_⟩
      · intro k hk
        rw [hstep k, ite_eq_right (by omega : ¬ m = k), zero_add]
        exact h2 k hk
      · rw [hstep m, ite_eq_left rfl]
        exact hcase
      · rw [hstep m, ite_eq_left rfl, Finset.sum_insert hj]
        linarith
    · have hcase' := not_lt.mp hcase
      have hz : ∑ i ∈ S, (if blk i = m + 1 then wgt i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => ite_eq_right (by have := h1 i hi; omega)
      refine ⟨m + 1, Function.update blk j m, fun i hi => Nat.le_succ_of_le (hupd i hi),
        ?_, ?_, ?_⟩
      · intro k hk
        rcases Nat.lt_or_ge k m with hk' | hk'
        · rw [hstep k, ite_eq_right (by omega : ¬ m = k), zero_add]
          exact h2 k hk'
        · have hkm : k = m := by omega
          rw [hkm, hstep m, ite_eq_left rfl]
          exact hcase'
      · rw [hstep (m + 1), ite_eq_right (by omega : ¬ m = m + 1), hz, add_zero]
        exact hL
      · rw [hstep (m + 1), ite_eq_right (by omega : ¬ m = m + 1), hz, add_zero, add_zero,
          Finset.sum_insert hj]
        push_cast
        nlinarith

/-- **Greedy blocks.** If `wgt i ≤ τ` on `S`, there are `m` and a labelling
`blk : ι → Fin (m + 1)` such that the blocks with label `< m` lie in `S` and
have weight at least `L`, and the weight of `S` is at most `(m + 1) (L + τ)`. -/
theorem exists_blocks {ι : Type*} [Fintype ι] [DecidableEq ι] (wgt : ι → ℝ) {τ L : ℝ}
    (hL : 0 < L) (hτ : 0 ≤ τ) (S : Finset ι) (hw : ∀ i ∈ S, wgt i ≤ τ) :
    ∃ (m : ℕ) (blk : ι → Fin (m + 1)), (∀ i, (blk i : ℕ) < m → i ∈ S)
      ∧ (∀ k : Fin (m + 1), (k : ℕ) < m → L ≤ ∑ i, if blk i = k then wgt i else 0)
      ∧ ∑ i ∈ S, wgt i ≤ ((m : ℝ) + 1) * (L + τ) := by
  obtain ⟨m, blk, h1, h2, h3, h4⟩ := exists_blocks_nat wgt hL S hw
  let bf : ι → Fin (m + 1) := fun i =>
    if h : i ∈ S ∧ blk i < m then ⟨blk i, Nat.lt_succ_of_lt h.2⟩ else Fin.last m
  have hbf_pos : ∀ i (h : i ∈ S ∧ blk i < m), bf i = ⟨blk i, Nat.lt_succ_of_lt h.2⟩ :=
    fun i h => dite_eq_left h
  have hbf_neg : ∀ i, ¬ (i ∈ S ∧ blk i < m) → bf i = Fin.last m := fun i h => dite_eq_right h
  have hval : ∀ i, (bf i : ℕ) < m → (i ∈ S ∧ blk i < m) := by
    intro i hi
    by_contra h
    rw [hbf_neg i h, Fin.val_last] at hi
    exact lt_irrefl _ hi
  have hiff : ∀ k : Fin (m + 1), (k : ℕ) < m → ∀ i, (bf i = k ↔ (i ∈ S ∧ blk i = (k : ℕ))) := by
    intro k hk i
    constructor
    · intro h
      have hi := hval i (by rw [h]; exact hk)
      refine ⟨hi.1, ?_⟩
      have h' := hbf_pos i hi
      rw [h] at h'
      exact (congrArg Fin.val h').symm
    · rintro ⟨hiS, hik⟩
      have hi : i ∈ S ∧ blk i < m := ⟨hiS, by omega⟩
      rw [hbf_pos i hi]
      exact Fin.ext hik
  refine ⟨m, bf, fun i hi => (hval i hi).1, ?_, ?_⟩
  · intro k hk
    have e : ∑ i, (if bf i = k then wgt i else 0)
        = ∑ i ∈ S, (if blk i = (k : ℕ) then wgt i else 0) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, hiff k hk i]
      simp
    rw [e]
    exact h2 k hk
  · nlinarith

end Tikhomirov.Rogozin
