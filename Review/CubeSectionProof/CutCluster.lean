module

public import Review.CubeSectionProof.CutPerturb

@[expose] public section
/-!
# A gap at the largest cost and a cluster near the smallest one
-/
noncomputable section
namespace CubeSections
open Finset CliqueCounts
open scoped Classical

lemma Cost.bound {V : Type} {m : ℕ} {f : Finset V → ℕ} (h : Cost m f) (S : Finset V) :
    f S ≤ m := by
  obtain ⟨Y,_,P,rfl,h⟩ := h
  rw [← h,Reader.loss]
  simpa [smul_eq_mul] using (sum_le_card_nsmul (univ : Finset Y)
    (fun y => if P.agrees S y then 0 else 1) (1:ℕ) (fun _ _ => by split <;> decide))

namespace Cuts
variable {V : Type} [Fintype V] [DecidableEq V] {A B S : Finset V} {t : ℕ}

namespace Balanced

variable (h : Balanced A B) (ht : 0 < t)
include h ht

omit ht in
lemma loss_min (j : Choices V t) (hs : S ≠ ∅) :
    2*unitSize (Fintype.card V) t*(#A+1) ≤ loss A B j S :=
  (Nat.mul_le_mul_left _ (h.min hs)).trans (Nat.le_add_right _ _)

lemma loss_high (j : Choices V t) (hs : S ∈ close V) :
    loss A B j S ≤ 2*unitSize (Fintype.card V) t*(#A+1) + 3*unitSize (Fintype.card V) t := by
  let U := unitSize (Fintype.card V) t
  have he := (near h hs).2.trans h.le
  have hs' := Nat.mul_le_mul_left (2*U) he
  rw [show #A+2 = (#A+1)+1 from rfl,Nat.mul_succ] at hs'
  have hu : supplement j S < U := supplement_lt ht j S
  unfold loss
  change 2*U*cut A B S + supplement j S ≤ 2*U*(#A+1) + 3*U
  omega

lemma loss_gap (j : Choices V t) (hs : S ≠ B) :
    loss A B j S + 3*unitSize (Fintype.card V) t < loss A B j B := by
  let U := unitSize (Fintype.card V) t
  have hS := h.gap hs
  rw [← h.peak] at hS
  have hs' : cut A B S + 2 ≤ cut A B B :=
    (Nat.add_le_add_left (by have := h.left; omega : 2 ≤ #A+1) _).trans hS
  have ht' := Nat.mul_le_mul_left (2*U) hs'
  rw [Nat.mul_add] at ht'
  have hu : supplement j S < U := supplement_lt ht j S
  change 2*U*cut A B S + supplement j S + 3*U < 2*U*cut A B B + supplement j B
  omega

end Balanced
end Cuts
end CubeSections
