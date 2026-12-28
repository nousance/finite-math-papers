module

public import Review.CubeSectionProof.GraphCoverage
public import Review.CubeSectionProof.CutCount

@[expose] public section
/-!
# The same labels with the base cut removed

With every comparison made to zero, the loss is an ordinary coverage
function. The two complete parts give the full degree already for graphs.
-/
noncomputable section
namespace CubeSections.Cuts
open Finset CliqueCounts
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {t m : ℕ}

private def marks (T : Finset V) := ∑ x : V, if {x} = T then 2^index x else 0

private lemma marks_tag (S : Finset V) : coverage marks S = tag S := by
  have he (T : Finset V) : (if Disjoint T S then 0 else marks T) =
      ∑ x : V, if {x} = T then (if x ∈ S then 2^index x else 0) else 0 := by
    unfold marks
    by_cases h : Disjoint T S
    · rw [ite_eq_left h]
      symm
      refine sum_eq_zero fun i _ => ?_
      split
      next he => subst T; simp at h; simp [h]
      · rfl
    rw [ite_eq_right h]
    apply sum_congr rfl
    intro x _
    split
    next he => subst T; simp at h; simp [h]
    · rfl
  unfold coverage
  simp_rw [he]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [tag,binarySum,sum_image index_inj.injOn,← sum_filter]
  congr 1
  ext
  simp

private def multiplicity (j : Choices V t) (T : Finset V) :=
  (digitGap (Fintype.card V)+1)*(2^Fintype.card V*counts j T + marks T)

private lemma labelled (j : Choices V t) :
    coverage (multiplicity j) = loss ∅ ∅ j := by
  funext S
  have l : loss ∅ ∅ j S = supplement j S := by simp [loss,cut,cross]
  rw [l,supplement,← marks_tag]
  simp only [coverage,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun T _ => by unfold multiplicity; split <;> simp

lemma rooted_cost (ht : 0 < t) (j : Choices V t) :
    Cost (unitSize (Fintype.card V) t) (loss ∅ ∅ j) := by simpa using loss_cost ht ∅ ∅ j

theorem rooted_graph (ht : 0 < t) (hm : unitSize (Fintype.card V) t ≤ m)
    (j : Choices V t) :
    2^m ≤ amount m ∅ ∅ j ∧ amount m ∅ ∅ j ∈ spectrum (Fintype.card V+m) := by
  have h := (rooted_cost ht j).pad hm
  have total := coverage_sum (multiplicity j) ∅
  rw [labelled] at total
  have fit : (∑ T, multiplicity j T) ≤ m := by
    have zero : multiplicity j ∅ = 0 := by simp [multiplicity,marks]
    simpa [← total,zero] using h.bound univ
  constructor
  · apply single_le_sum (f := fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _) (top_place m ∅ ∅ j)
  rw [amount,binarySum,places,sum_image (place_inj h).injOn,← labelled]
  exact graph_coverage _ fit

end CubeSections.Cuts
