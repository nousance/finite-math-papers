module

public import Review.ExpansionSuppProof.SecondCodes
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # The histogram of the 160 and 240 codes -/

namespace FiniteMath.Boundary.Expansion.Supp.Second

open Finset

/-- The pair, its relative sign, and the digits of the circuit signs. -/
abbrev Code (s : ℕ) := (Fin s × Fin s) × Bool × Fin (2^s)

def valid (s : ℕ) : Finset (Code s) :=
  univ.filter fun z => z.1.1 < z.1.2 ∧ normal s z.1.1 z.1.2 z.2.2 = true

/-- One if the value is v. -/
def hit (s : ℕ) (v : ℤ) (i j : ℕ) (o : Bool) (c : ℕ) : ℕ := bif value s i j o c == v then 1 else 0

def tally (s : ℕ) (v : ℤ) : ℕ :=
  fold (fun j => fold (fun i => fold (fun c =>
    bif normal s i j c then Nat.add (hit s v i j true c) (hit s v i j false c) else 0) (2^s)) j) s

theorem tally_five : tally 5 (-24) = 30 ∧ tally 5 (-8) = 60 ∧ tally 5 8 = 30 ∧ tally 5 24 = 40 := by
  decide +kernel

theorem tally_six : tally 6 (-72) = 15 ∧ tally 6 (-24) = 75 ∧ tally 6 (-8) = 45 ∧
    tally 6 24 = 60 ∧ tally 6 40 = 45 := by
  decide +kernel

theorem range_five : codes 5 (fun i j o c =>
    decide (value 5 i j o c ∈ ({-24, -8, 8, 24} : Finset ℤ))) = true := by
  decide +kernel

theorem range_six : codes 6 (fun i j o c =>
    decide (value 6 i j o c ∈ ({-72, -24, -8, 24, 40} : Finset ℤ))) = true := by
  decide +kernel

theorem mem_range_of {s : ℕ} {S : Finset ℤ} (h : codes s (fun i j o c =>
    decide (value s i j o c ∈ S)) = true) :
    ∀ z ∈ valid s, value s z.1.1 z.1.2 z.2.1 z.2.2 ∈ S := by
  intro z hz
  obtain ⟨h1, h2⟩ := (mem_filter.mp hz).2
  exact of_decide_eq_true (codes_iff.mp h _ z.1.2.isLt _ h1 _ z.2.2.isLt h2 z.2.1)

theorem card_tally (s : ℕ) (v : ℤ) :
    ((valid s).filter fun z => value s z.1.1 z.1.2 z.2.1 z.2.2 = v).card = tally s v := by
  let g : ℕ → ℕ → ℕ → ℕ := fun i j c =>
    bif normal s i j c then Nat.add (hit s v i j true c) (hit s v i j false c) else 0
  have h1 (j : ℕ) (hj : j < s) : fold (fun i => fold (g i j) (2^s)) j =
      ∑ i : Fin s, if i.val < j then ∑ c : Fin (2^s), g i j c else 0 := by
    rw [fold_eq, Fin.sum_univ_eq_sum_range (fun i => if i < j then ∑ c : Fin (2^s), g i j c else 0) s,
      ← sum_filter]
    refine sum_congr ?_ fun i _ => ?_
    · ext i
      rw [mem_filter, mem_range, mem_range]
      omega
    · rw [fold_eq, Fin.sum_univ_eq_sum_range (g i j)]
  have h2 : tally s v = ∑ j : Fin s, ∑ i : Fin s, if i < j then ∑ c : Fin (2^s), g i j c else 0 := by
    rw [tally, fold_eq, ← Fin.sum_univ_eq_sum_range (fun j => fold (fun i => fold (g i j) (2^s)) j) s]
    exact sum_congr rfl fun j _ => h1 j j.isLt
  rw [h2, sum_comm, valid, filter_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [hij, true_and, g, hit]
    cases normal s i j c
    · simp
    · simp [beq_iff_eq, Bool.cond_eq_ite]
  · simp [hij]

theorem card_valid : (valid 5).card = 160 ∧ (valid 6).card = 240 := by
  obtain ⟨a1, a2, a3, a4⟩ := tally_five
  obtain ⟨b1, b2, b3, b4, b5⟩ := tally_six
  rw [card_eq_sum_card_fiberwise (mem_range_of range_five),
    card_eq_sum_card_fiberwise (mem_range_of range_six)]
  simp only [card_tally]
  constructor
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      a1, a2, a3, a4]
    rfl
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, b1, b2, b3, b4, b5]
    rfl

end FiniteMath.Boundary.Expansion.Supp.Second
