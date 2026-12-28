module

public import Review.SymmSharpProof.Level

@[expose] public section

/-! # Counting compatible lists at one dimension

A stage treats all positions of dimension greater than q as active.
The inactive positions are handed to the next stage. Replacing a fixed
position by a singleton keeps the index type unchanged. Its actual mass
is charged from then on. The potential is a power of the total active
mass, cut off below one.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s R q : ℕ} {H A η : ℝ} {u : Fin s → Bool → ℝ}

abbrev State (s R : ℕ) := Fin R → Finset (Cube s)

def legal (U : Board s) (X : State s R) : Finset (Fin R → Cube s) :=
  univ.filter fun z => (∀ i, z i ∈ X i) ∧ ∀ i j, i ≠ j → Compatible U (z i) (z j)

def weight (u : Fin s → Bool → ℝ) (z : Fin R → Cube s) : ℝ := ∏ i, wgt u (z i)

def count (U : Board s) (u : Fin s → Bool → ℝ) (X : State s R) :=
  mass (weight u) (legal U X)

def active (q : ℕ) (X : Finset (Cube s)) := if q < dim X then X else ∅

def total (u : Fin s → Bool → ℝ) (q : ℕ) (X : State s R) : ℝ :=
  ∑ i, mass (wgt u) (active q (X i))

def ticket (u : Fin s → Bool → ℝ) (H : ℝ) (X : Finset (Cube s)) : ℝ :=
  if dim X = 0 then mass (wgt u) X else H

def price (u : Fin s → Bool → ℝ) (H A : ℝ) (q : ℕ) (X : Finset (Cube s)) :=
  ticket u H X * (if q < dim X then A else 1)

def bill (u : Fin s → Bool → ℝ) (H A : ℝ) (q : ℕ) (X : State s R) : ℝ :=
  ∏ i, price u H A q (X i)

def potential (w : ℝ) (r : ℕ) := (max 1 w)^r

theorem dim_le {X Y : Finset (Cube s)} (h : X ⊆ Y) : dim X ≤ dim Y :=
  Submodule.finrank_mono (diffs_mono h)

theorem dim_singleton (x : Cube s) : dim {x} = 0 := by
  have h : diffs {x} = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro v ⟨y,hy,z,hz,rfl⟩
    rw [mem_singleton.1 hy, mem_singleton.1 hz, sub_self]
    exact Submodule.zero_mem _
  rw [dim, h, finrank_bot]

theorem active_sub (q : ℕ) (X : Finset (Cube s)) : active q X ⊆ X := by
  unfold active; split <;> simp

theorem active_mono {X Y : Finset (Cube s)} (h : X ⊆ Y) : active q X ⊆ active q Y := by
  have := dim_le h
  unfold active
  split_ifs <;> first | assumption | omega | exact empty_subset _

variable {a : ℝ} (hu : IsGrid a u) (H1 : 1 ≤ H) (A1 : 1 ≤ A)
include hu

theorem wt_nonneg (z : Fin R → Cube s) : 0 ≤ weight u z :=
  prod_nonneg fun _ _ => hu.wgt_nonneg _

theorem total_mono {X Y : State s R} (sub : ∀ i, X i ⊆ Y i) :
    total u q X ≤ total u q Y :=
  sum_le_sum fun i _ => mass_mono hu.wgt_nonneg (active_mono (sub i))

theorem total_single (X : State s R) (i : Fin R) (hi : q < dim (X i)) :
    mass (wgt u) (X i) ≤ total u q X := by
  have h := single_le_sum (f := fun i => mass (wgt u) (active q (X i)))
    (fun i _ => mass_nonneg hu.wgt_nonneg _) (mem_univ i)
  rwa [active, ite_eq_left hi] at h

include H1

theorem ticket_le (X : Finset (Cube s)) : ticket u H X ≤ H := by
  unfold ticket
  split_ifs with h
  · have card := card_le_diffs X
    rw [show Module.finrank ℚ (diffs X) = 0 from h, pow_zero] at card
    refine le_trans (b := (X.card:ℝ)) ?_ ((Nat.cast_le_one.mpr card).trans H1)
    unfold mass
    simpa using sum_le_sum (s := X) (fun x _ => hu.wgt_le_one x)
  · exact le_rfl

theorem ticket_nonneg (X : Finset (Cube s)) : 0 ≤ ticket u H X := by
  unfold ticket; split
  · exact mass_nonneg hu.wgt_nonneg _
  · exact zero_le_one.trans H1

include A1

theorem price_nonneg (q : ℕ) (X : Finset (Cube s)) : 0 ≤ price u H A q X :=
  mul_nonneg (ticket_nonneg hu H1 X) (by split <;> linarith)

theorem bill_nonneg (q : ℕ) (X : State s R) : 0 ≤ bill u H A q X :=
  prod_nonneg fun _ _ => price_nonneg hu H1 A1 _ _

theorem price_mono {X Y : Finset (Cube s)} (sub : X ⊆ Y) :
    price u H A q X ≤ price u H A q Y := by
  have dims := dim_le sub
  have tickets : ticket u H X ≤ ticket u H Y := by
    by_cases hy : dim Y = 0
    · simp only [ticket, hy, show dim X = 0 by omega, ite_true]
      exact mass_mono hu.wgt_nonneg sub
    · rw [show ticket u H Y = H from ite_eq_right hy]
      exact ticket_le hu H1 X
  exact mul_le_mul tickets (by split_ifs <;> linarith)
    (by split <;> linarith) (ticket_nonneg hu H1 Y)

theorem bill_mono {X Y : State s R} (sub : ∀ i, X i ⊆ Y i) :
    bill u H A q X ≤ bill u H A q Y :=
  prod_le_prod₀ (fun _ _ => price_nonneg hu H1 A1 _ _) fun i _ => price_mono hu H1 A1 (sub i)

omit hu H1 A1 in
theorem bill_update (X : State s R) (i : Fin R) (Y : Finset (Cube s)) :
    bill u H A q (Function.update X i Y) =
      price u H A q Y * ∏ k ∈ univ.erase i, price u H A q (X k) := by
  unfold bill
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.1 hk).1]

omit hu H1 A1 in
theorem price_high {X : Finset (Cube s)} (hi : q < dim X) :
    price u H A q X = H*A := by
  rw [price, ticket, ite_eq_left hi, ite_eq_right (by omega : dim X ≠ 0)]

theorem bill_drop (X : State s R) (i : Fin R) (hi : q < dim (X i))
    (Y : Finset (Cube s)) (small : dim Y ≤ q) :
    bill u H A q (Function.update X i Y) ≤ A⁻¹ * bill u H A q X := by
  rw [bill_update]
  conv_rhs => rw [bill, ← mul_prod_erase _ _ (mem_univ i), price_high hi, ← mul_assoc]
  have a0 : 0 < A := by linarith
  rw [show A⁻¹*(H*A) = H by field_simp]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => price_nonneg hu H1 A1 _ _)
  rw [price, ite_eq_right (not_lt.2 small), mul_one]
  exact ticket_le hu H1 Y

omit hu H1 A1 in
theorem size_lt {X Y : State s R} (sub : ∀ i, Y i ⊆ X i) (ne : Y ≠ X) :
    (∑ i, (Y i).card) < ∑ i, (X i).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.1 ne
  exact sum_lt_sum (fun j _ => card_le_card (sub j)) ⟨i, mem_univ _, card_lt_card
    ⟨sub i, fun h => hi (Subset.antisymm (sub i) h)⟩⟩

end FiniteMath.SymmWeight.Sharp
