module

public import Review.ExpansionProof.LinkBorderRank

@[expose] public section

/-!
# Exact rectangular transfer from fair bits to fair signs

Every bit interior has 2^(m+n+1) equally weighted sign extensions.
The extra row and the extra unit of rank cancel in the row deficiency.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset
open scoped Classical

namespace Border

variable {m n : ℕ}

def assemble (B : Fin m → Fin n → Bool) (d : Edge m n) :
    Fin (m+1) → Fin (n+1) → Bool :=
  fun i j => Fin.cases (d.1 i) (fun t =>
    Fin.cases (d.2 t) (fun s => B s t ^^ (d.1 s.succ ^^ (d.1 0 ^^ d.2 t))) i) j

private theorem cancel (x y : Bool) : (x ^^ y ^^ y) = x := by
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Interior and border can be specified independently. -/
def split (m n : ℕ) :
    (Fin (m+1) → Fin (n+1) → Bool) ≃ (Fin m → Fin n → Bool) × Edge m n where
  toFun x := (interior x, edge x)
  invFun p := assemble p.1 p.2
  left_inv x := by
    funext i j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact cancel _ _
  right_inv p := by
    apply Prod.ext
    · funext i j
      exact cancel _ _
    · rfl

/-- Exact multiplicity for every event on the normalized interior. -/
theorem count (P : (Fin m → Fin n → Bool) → Prop)
    (Q : (Fin (m+1) → Fin (n+1) → Bool) → Prop) [DecidablePred P] [DecidablePred Q]
    (he : ∀ x, Q x ↔ P (interior x)) :
    ((univ : Finset (Fin (m+1) → Fin (n+1) → Bool)).filter Q).card =
      ((univ : Finset (Fin m → Fin n → Bool)).filter P).card * 2^(m+n+1) := by
  have h : Nat.card {x : Fin (m+1) → Fin (n+1) → Bool // Q x} =
      Nat.card {B : Fin m → Fin n → Bool // P B} * Nat.card (Edge m n) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (((split m n).subtypeEquiv
      (q := fun p => P p.1) he).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Edge, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add,
    show m+1+n = m+n+1 by omega] using h

end Border

/-- Uniform rectangular bits and the one-row, one-column larger sign
array have identical distributions of row deficiency. This covers
both exact values and upper tails, including empty rectangles. -/
theorem border_rankMass (point : Bool) (m n k : ℕ) :
    rankMass true point m n k = rankMass false point (m+1) (n+1) k := by
  let P := fun x : Fin m → Fin n → Bool =>
    if point then (array true x).rank + k = m else (array true x).rank + k ≤ m
  have he (x : Fin (m+1) → Fin (n+1) → Bool) :
      (if point then (array false x).rank + k = m+1 else (array false x).rank + k ≤ m+1) ↔
        P (Border.interior x) := by
    rw [Border.rank_sign]
    unfold P
    split <;> omega
  have hm : (m+1)*(n+1) = m*n + (m+n+1) := by
    rw [Nat.succ_mul, Nat.mul_succ]
    omega
  unfold rankMass
  rw [Border.count P _ he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hm,
    pow_add (2:ℝ) (m*n) (m+n+1),
    mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)]

end FiniteMath.Boundary.Links
end
