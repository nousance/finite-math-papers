module

public import Review.BinaryProductProof.SignedAssignments

@[expose] public section

/-!
# The observed population

Types are equivalence classes of labelled rows, defined on the
matrix itself. The deletion test removes all copies of a chosen
class, including copies in the opposite orientation.
-/

noncomputable section
namespace SignProjection.Labels
open Finset
open scoped Classical

variable {A B I J : Type}

def types (X : Matrix A B ℝ) : Setoid A where
  r := Same X
  iseqv := {
    refl := fun i => ⟨false,fun _ => rfl⟩
    symm := by
      rintro i j ⟨s,h⟩
      exact ⟨s,fun k => by rw [h,turn_twice]⟩
    trans := by
      rintro i j k ⟨s,h⟩ ⟨t,g⟩
      exact ⟨s ^^ t,fun a => by rw [h,g,turn_product]⟩
  }

abbrev Types (X : Matrix A B ℝ) := Quotient (types X)

def observed (X : Matrix A B ℝ) := Quotient.mk (types X)

lemma same_class {X : Matrix A B ℝ} {i j : A} :
    observed X i = observed X j ↔ Same X i j := Quotient.eq

lemma representative (X : Matrix A B ℝ) (u : Types X) : observed X u.out = u :=
  Quotient.out_eq u

lemma expansion_equiv {M : Matrix I J ℝ} (hr : Reduced M.row)
    {f : A → Bool × I} {g : B → Bool × J} (hf : Covers f) (hg : Covers g) :
    ∃ e : Types (expand M f g) ≃ I, ∀ i, e (observed (expand M f g) i) = (f i).2 := by
  let P : Types (expand M f g) → I :=
    Quotient.lift (fun i => (f i).2) (fun i j => (same_iff_label hr f hg i j).mp)
  have inj : Function.Injective P := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ i j =>
      exact fun e => same_class.mpr ((same_iff_label hr f hg i j).mpr e)
  have surj : Function.Surjective P := by
    intro i
    obtain ⟨j,hj⟩ := hf i
    exact ⟨observed _ j,hj⟩
  exact ⟨Equiv.ofBijective P ⟨inj,surj⟩,fun _ => rfl⟩

section Observed

variable [Fintype A] [Fintype B]

def count (X : Matrix A B ℝ) := Fintype.card (Types X)

def SurvivesTypes (X : Matrix A B ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset (Types X), #E < l →
    (X.submatrix (Subtype.val : {i : A // observed X i ∉ E} → A) id).rank = X.rank

structure Qualifies (X : Matrix A B ℝ) (r l : ℕ) : Prop where
  sign : ∀ i j, IsSign (X i j)
  rank : X.rank = r
  rows : r < count X
  cols : r < count X.transpose
  keepRows : count X.transpose ≤ count X → SurvivesTypes X l
  keepCols : count X ≤ count X.transpose → SurvivesTypes X.transpose l

variable [Fintype I] [Fintype J] {M : Matrix I J ℝ}
variable {f : A → Bool × I} {g : B → Bool × J} {r l : ℕ}

omit [Fintype B] [Fintype J] in
lemma observed_size (hr : Reduced M.row) (hf : Covers f) (hg : Covers g) :
    count (expand M f g) = Fintype.card I := by
  obtain ⟨e,_⟩ := expansion_equiv hr hf hg
  exact Fintype.card_congr e

lemma expand_survives (hr : Reduced M.row) (hf : Covers f) (hg : Covers g)
    (keep : Survives M l) : SurvivesTypes (expand M f g) l := by
  obtain ⟨e,eq⟩ := expansion_equiv hr hf hg
  intro E he
  have pred : (fun i => observed (expand M f g) i ∉ E) =
      (fun i => (f i).2 ∉ E.map e.toEmbedding) := by
    funext i
    rw [mem_map_equiv,← eq,e.symm_apply_apply]
  rw [pred, erase_labels M hf hg,expand_rank M hf hg]
  exact keep (E.map e.toEmbedding) (by rwa [card_map])

theorem Eligible.qualifies (p : Eligible M r l) (hf : Covers f) (hg : Covers g) :
    Qualifies (expand M f g) r l := by
  have row := observed_size p.row hf hg
  have col : count (expand M f g).transpose = Fintype.card J := by
    rw [expand_transpose]
    exact observed_size p.col hg hf
  refine ⟨expand_signed p.sign f g,(expand_rank M hf hg).trans p.rank,
    by rw [row]; exact p.rows,by rw [col]; exact p.cols,?_,?_⟩
  · intro le
    exact expand_survives p.row hf hg (p.keepRows (by rwa [← col,← row]))
  · intro le
    rw [expand_transpose]
    exact expand_survives p.col hg hf (p.keepCols (by rwa [← col,← row]))

end Observed
end SignProjection.Labels
