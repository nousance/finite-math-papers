module

public import Review.CubeSectionProof.CutLabels
public import Review.CubeSectionProof.CliqueObstruction

@[expose] public section
/-!
# Perturbing the balanced cut while preserving both gaps

R is one more than the required spacing between binary places.
One unit U = R 2^d (2^d t) pays for all labels and multiplicities.
Use 2U copies of each edge of the balanced cut. Each perturbation is
strictly below U. Its label can be recovered even without the assignment.
-/
noncomputable section
namespace CubeSections.Cuts
open Finset CliqueCounts
open scoped Classical

def unitSize (d t : ℕ) := (digitGap d + 1) * 2^d * (2^d*t)

variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}

def supplement (j : Choices V t) (S : Finset V) :=
  (digitGap (Fintype.card V) + 1) *
    (2^Fintype.card V * coverage (counts j) S + tag S)

def loss (A B : Finset V) (j : Choices V t) (S : Finset V) :=
  2 * unitSize (Fintype.card V) t * cut A B S + supplement j S

lemma supplement_cost (ht : 0 < t) (j : Choices V t) :
    Cost (unitSize (Fintype.card V) t) (supplement j) := by
  let d := Fintype.card V
  have h := (((coverage_cost (counts j)).scale (2^d)).add (tag_cost V)).scale (digitGap d + 1)
  apply h.pad
  rw [unitSize,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (counts_lt ht j)

lemma supplement_lt (ht : 0 < t) (j : Choices V t) (S : Finset V) :
    supplement j S < unitSize (Fintype.card V) t := by
  unfold supplement unitSize
  rw [mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos _)
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ ((coverage_le _ S).trans_lt (counts_lt ht j)))
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left (tag_lt S) _

lemma loss_cost (ht : 0 < t) (A B : Finset V) (j : Choices V t) :
    Cost ((2*((#A+1)*#B)+1)*unitSize (Fintype.card V) t) (loss A B j) := by
  rw [Nat.succ_mul,mul_right_comm 2]
  exact ((cut_cost A B).scale _).add (supplement_cost ht j)

@[simp] lemma loss_zero (A B : Finset V) (j : Choices V t) : loss A B j ∅ = 0 := by
  simp [loss,cut,cross,supplement,coverage]

private def quotient (A B : Finset V) (j : Choices V t) (S : Finset V) :=
  2*(2^Fintype.card V*t)*cut A B S + coverage (counts j) S

private lemma decompose (A B : Finset V) (j : Choices V t) (S : Finset V) :
    loss A B j S = (digitGap (Fintype.card V) + 1) *
      (tag S + 2^Fintype.card V * quotient A B j S) := by
  unfold loss unitSize supplement quotient
  ring

lemma recover_label {A B S T : Finset V} {j k : Choices V t}
    (h : loss A B j S = loss A B k T) : S = T := by
  rw [decompose,decompose] at h
  have h' := congrArg (· % 2^Fintype.card V) (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h)
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (tag_lt S),Nat.mod_eq_of_lt (tag_lt T)] at h'
  exact tag_inj h'

lemma recover_loss {A B : Finset V} {j k : Choices V t} (h : loss A B j = loss A B k) :
    j = k := by
  apply recover_choices
  funext S
  have hs := congrFun h S
  unfold loss supplement at hs
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel hs)))

lemma loss_spacing {A B S T : Finset V} {j : Choices V t} (h : loss A B j S < loss A B j T) :
    loss A B j S + digitGap (Fintype.card V) < loss A B j T := by
  rw [decompose,decompose] at h ⊢
  have h' := Nat.lt_of_mul_lt_mul_left h
  have step := Nat.mul_le_mul_left (digitGap (Fintype.card V)+1) h'
  rw [Nat.mul_succ] at step
  omega

end CubeSections.Cuts
