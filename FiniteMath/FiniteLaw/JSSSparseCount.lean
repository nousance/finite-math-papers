module

public import FiniteMath.FiniteLaw.JSSResample
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial cost for choices of exposed indices

Each bounded set is padded to a fixed-length list with entries in the
index set plus one extra symbol. Each pivot map has bounded domain.
No ordering of the many unexposed indices needs to be encoded.
-/

noncomputable section
open Finset
open scoped Classical
namespace JSS.Sparse

variable {n c k : ℕ}

abbrev Small (n c : ℕ) := {S : Finset (Fin n) // S.card ≤ c}

def padding (S : Small n c) (i : Fin c) : Option (Fin n) :=
  if h : i.val < S.val.card then some (S.val.equivFin.symm ⟨i.val,h⟩).val else none

lemma mem_padding (S : Small n c) (x : Fin n) :
    x ∈ S.val ↔ ∃ i, padding S i = some x := by
  constructor
  · intro hx
    let y : ↥S.val := ⟨x,hx⟩
    let j := S.val.equivFin y
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt S.property⟩, ?_⟩
    rw [padding, dite_eq_left j.isLt]
    exact congrArg (fun z : ↥S.val => some z.val) (S.val.equivFin.symm_apply_apply y)
  · rintro ⟨i,hi⟩
    unfold padding at hi
    split at hi
    next h =>
      have e := Option.some.inj hi
      exact e ▸ (S.val.equivFin.symm ⟨i.val,h⟩).property
    next => contradiction

lemma card_small (n c : ℕ) : Fintype.card (Small n c) ≤ (n+1)^c := by
  have hinj : Function.Injective (padding (n := n) (c := c)) := by
    intro S T h
    apply Subtype.ext
    ext x
    rw [mem_padding, mem_padding, h]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hinj

abbrev PivotMaps (n c : ℕ) :=
  Σ r : Fin (c + 1), (Fin r.val → Fin n) × (Fin r.val → Fin n)

lemma card_pivotMaps (n c : ℕ) :
    Fintype.card (PivotMaps n c) ≤ (c+1) * ((n+1)^c * (n+1)^c) := by
  rw [show Fintype.card (PivotMaps n c) = _ from Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (c+1), (n+1)^c * (n+1)^c := by
      refine sum_le_sum fun r _ => ?_
      have hr : n ^ r.val ≤ (n+1)^c :=
        (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt_succ r.isLt))
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul hr hr
    _ = _ := by simp

abbrev Label (n c k : ℕ) :=
  Small n c × Small n c × PivotMaps n c × Fin (k + 1)

lemma card_label (n c k : ℕ) :
    Fintype.card (Label n c k) ≤ (k+1) * (c+1) * (n+1)^(4*c) := by
  unfold Label
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul (card_small n c) (Nat.mul_le_mul (card_small n c)
    (Nat.mul_le_mul (card_pivotMaps n c) (Nat.le_refl (k+1))))).trans ?_
  rw [Nat.mul_comm 4, pow_mul]
  exact le_of_eq (by ring)

end JSS.Sparse
