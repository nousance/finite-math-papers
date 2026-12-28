module

public import FiniteMath.FiniteLaw.JSSMultiplicityEvents
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Canonical labels for the dominant events

A proportional support uses its least coordinate as anchor and stores
exactly k multipliers, one at every other coordinate. Labels are kept even
when their events have mass zero. Equality of labels is therefore distinct
from equality of the events on a particular alphabet.
-/

namespace JSS.Multiplicity

open Finset Matrix
open scoped Classical
noncomputable section

abbrev ZeroLabel (n k : ℕ) := {S : Finset (Fin n) // S.card = k}
abbrev PropSupport (n k : ℕ) := {S : Finset (Fin n) // S.card = k + 1}

def anchor {n k : ℕ} (S : PropSupport n k) : Fin n :=
  S.val.min' (Finset.card_pos.mp (by rw [S.property]; omega))

theorem anchor_mem {n k : ℕ} (S : PropSupport n k) : anchor S ∈ S.val :=
  Finset.min'_mem _ _

theorem card_erase_anchor {n k : ℕ} (S : PropSupport n k) :
    (S.val.erase (anchor S)).card = k := by
  rw [Finset.card_erase_of_mem (anchor_mem S), S.property]
  omega

abbrev PropLabel {F : Type*} (G : Finset F) (n k : ℕ) :=
  Σ S : PropSupport n k, (S.val.erase (anchor S) → G)

abbrev RowLabel {F : Type*} (G : Finset F) (n k : ℕ) :=
  ZeroLabel n k ⊕ PropLabel G n k

abbrev Label {F : Type*} (G : Finset F) (n k : ℕ) := Bool × RowLabel G n k

variable {F : Type*} [Field F] {G : Finset F} {n k : ℕ}

def propMultiplier (P : PropLabel G n k) (i : Fin n) : F :=
  if hi : i ∈ P.1.val.erase (anchor P.1) then (P.2 ⟨i, hi⟩ : F) else 1

@[simp] theorem propMultiplier_anchor (P : PropLabel G n k) :
    propMultiplier P (anchor P.1) = 1 := by
  simp [propMultiplier]

@[simp] theorem propMultiplier_erase (P : PropLabel G n k)
    (i : P.1.val.erase (anchor P.1)) : propMultiplier P i = (P.2 i : F) := by
  simp [propMultiplier, i.property]

def zeroSpace (Z : ZeroLabel n k) : Submodule F (Fin n → F) where
  carrier := {x | ∀ i ∈ Z.val, x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

def propSpace (P : PropLabel G n k) : Submodule F (Fin n → F) where
  carrier := {x | ∀ i ∈ P.1.val, x i = propMultiplier P i * x (anchor P.1)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = propMultiplier P i * (x (anchor P.1) + y (anchor P.1))
    rw [hx i hi, hy i hi, mul_add]
  smul_mem' := by
    intro c x hx i hi
    change c * x i = propMultiplier P i * (c * x (anchor P.1))
    rw [hx i hi]
    ring

@[simp] theorem mem_zeroSpace (Z : ZeroLabel n k) (x : Fin n → F) :
    x ∈ zeroSpace Z ↔ ∀ i ∈ Z.val, x i = 0 := Iff.rfl

@[simp] theorem mem_propSpace (P : PropLabel G n k) (x : Fin n → F) :
    x ∈ propSpace P ↔ ∀ i ∈ P.1.val, x i = propMultiplier P i * x (anchor P.1) := Iff.rfl

def rowSpace : RowLabel G n k → Submodule F (Fin n → F)
  | .inl Z => zeroSpace Z
  | .inr P => propSpace P

def rowSupport : RowLabel G n k → Finset (Fin n)
  | .inl Z => Z.val
  | .inr P => P.1.val

def rowEvent (L : RowLabel G n k) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ j, X.col j ∈ rowSpace L

def labelEvent (L : Label G n k) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  if L.1 then rowEvent L.2 Xᵀ else rowEvent L.2 X

omit [Field F] in
theorem rowSupport_card_le (L : RowLabel G n k) : (rowSupport L).card ≤ k + 1 := by
  cases L with
  | inl Z => simp [rowSupport, Z.property]
  | inr P => simp [rowSupport, P.1.property]

theorem card_zeroLabel (n k : ℕ) : Fintype.card (ZeroLabel n k) = n.choose k := by
  simpa only [ZeroLabel, Fintype.card_fin] using (Fintype.card_finset_len (α := Fin n) k)

theorem card_propSupport (n k : ℕ) : Fintype.card (PropSupport n k) = n.choose (k + 1) := by
  simpa only [PropSupport, Fintype.card_fin] using (Fintype.card_finset_len (α := Fin n) (k + 1))

omit [Field F] in
theorem card_propLabel (G : Finset F) (n k : ℕ) :
    Fintype.card (PropLabel G n k) = n.choose (k + 1) * G.card ^ k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, card_erase_anchor]
  simp [Nat.mul_comm]

omit [Field F] in
theorem card_rowLabel (G : Finset F) (n k : ℕ) :
    Fintype.card (RowLabel G n k) = n.choose k + n.choose (k + 1) * G.card ^ k := by
  simp only [RowLabel, Fintype.card_sum, card_zeroLabel, card_propLabel]

omit [Field F] in
theorem card_label (G : Finset F) (n k : ℕ) :
    Fintype.card (Label G n k) = 2 * n.choose k + 2 * G.card ^ k * n.choose (k + 1) := by
  simp only [Label, Fintype.card_prod, Fintype.card_bool, card_rowLabel]
  ring

end
end JSS.Multiplicity
