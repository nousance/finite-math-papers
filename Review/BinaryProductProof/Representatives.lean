module

public import Review.BinaryProductProof.ObservedTypes

@[expose] public section

/-!
# Choosing one representative of each observed class

This is the converse to the signed assignment construction. It does
not assume ordered rows, a normal form or a preferred orientation.
-/

noncomputable section
namespace SignProjection.Labels
open Finset
open scoped Classical

variable {A B : Type}

def reps (X : Matrix A B ℝ) : Matrix (Types X) (Types X.transpose) ℝ :=
  X.submatrix Quotient.out Quotient.out

lemma reps_transpose (X : Matrix A B ℝ) : reps X.transpose = (reps X).transpose := rfl

lemma same_out (X : Matrix A B ℝ) (i : A) : Same X i (observed X i).out :=
  same_class.mp (representative _ _).symm

def chosen (X : Matrix A B ℝ) (i : A) : Bool × Types X :=
  (Classical.choose (same_out X i), observed X i)

lemma chosen_covers (X : Matrix A B ℝ) : Covers (chosen X) :=
  Quotient.mk_surjective

lemma chosen_eq (X : Matrix A B ℝ) (i : A) (j : B) :
    X i j = turn (chosen X i).1 (X (observed X i).out j) :=
  Classical.choose_spec (same_out X i) j

lemma reproduce (X : Matrix A B ℝ) : expand (reps X) (chosen X) (chosen X.transpose) = X := by
  ext i j
  change turn (chosen X i).1 (turn (chosen X.transpose j).1
    (X (observed X i).out (observed X.transpose j).out)) = X i j
  rw [chosen_eq X i j]
  exact congrArg (turn (chosen X i).1) (chosen_eq X.transpose j (observed X i).out).symm

lemma same_reps {X : Matrix A B ℝ} {u v : Types X} (same : Same (reps X) u v) :
    u = v := by
  obtain ⟨s,h⟩ := same
  have eq : Same X u.out v.out := by
    refine ⟨s,fun j => ?_⟩
    have a := chosen_eq X.transpose j u.out
    have b := chosen_eq X.transpose j v.out
    simp only [Matrix.transpose_apply] at a b
    rw [a,b,turn_order s]
    exact congrArg (turn (chosen X.transpose j).1) (h (observed X.transpose j))
  have out := same_class.mpr eq
  rwa [representative,representative] at out

lemma reps_reduced [Nonempty B] {X : Matrix A B ℝ} (sign : ∀ i j, IsSign (X i j)) :
    Reduced (reps X).row := by
  constructor
  · exact fun _ _ h => same_reps ⟨false,h⟩
  · intro u v h
    have eq : u = v := same_reps ⟨true,h⟩
    subst v
    let j := observed X.transpose (Classical.arbitrary B)
    exact (sign u.out j.out).ne_neg (h j)

section Rank

variable [Fintype A] [Fintype B] {X : Matrix A B ℝ} {l r : ℕ}

lemma reps_rank (X : Matrix A B ℝ) : (reps X).rank = X.rank := by
  have e := expand_rank (reps X) (chosen_covers X) (chosen_covers X.transpose)
  rw [reproduce] at e
  exact e.symm

lemma reps_survives (h : SurvivesTypes X l) : Survives (reps X) l := by
  intro E he
  have e := erase_labels (reps X) (chosen_covers X) (chosen_covers X.transpose) E
  rw [reproduce] at e
  rw [← e,reps_rank]
  exact h E he

theorem Qualifies.eligible [Nonempty A] [Nonempty B] (p : Qualifies X r l) :
    Eligible (reps X) r l where
  sign u v := p.sign u.out v.out
  row := reps_reduced p.sign
  col := reps_reduced (X:=X.transpose) (fun i j => p.sign j i)
  rank := (reps_rank _).trans p.rank
  rows := p.rows
  cols := p.cols
  keepRows h := reps_survives (p.keepRows h)
  keepCols h := reps_survives (p.keepCols h)

end Rank
end SignProjection.Labels
