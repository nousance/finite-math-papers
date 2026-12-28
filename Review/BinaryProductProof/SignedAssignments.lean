module

public import Review.BinaryProductProof.RectangularOptimum

@[expose] public section

/-!
# Signed assignments to a reduced matrix

Only the type labels must be surjective. Orientations are independent.
We check rank and the rank after erasing whole types on the labelled side.
-/

noncomputable section
namespace SignProjection.Labels
open Finset
open scoped Classical

variable {I J A B : Type}

def expand (M : Matrix I J ℝ) (f : A → Bool × I) (g : B → Bool × J) : Matrix A B ℝ :=
  Matrix.of fun i j => turn (f i).1 (turn (g j).1 (M (f i).2 (g j).2))

def Covers (f : A → Bool × I) : Prop := Function.Surjective fun i => (f i).2

def Same (X : Matrix A B ℝ) (i j : A) : Prop :=
  ∃ s : Bool, ∀ k, X i k = turn s (X j k)

lemma turn_order (a b : Bool) (x : ℝ) : turn a (turn b x) = turn b (turn a x) := by
  cases a <;> cases b <;> rfl

lemma turn_twice (a : Bool) (x : ℝ) : turn a (turn a x) = x := by
  cases a <;> simp [turn]

lemma turn_product (a b : Bool) (x : ℝ) : turn a (turn b x) = turn (a ^^ b) x := by
  cases a <;> cases b <;> simp [turn]

lemma turn_sign (a : Bool) {x : ℝ} (h : IsSign x) : IsSign (turn a x) := by
  cases a
  · exact h
  · exact h.neg

lemma expand_signed {M : Matrix I J ℝ} (hs : ∀ i j, IsSign (M i j))
    (f : A → Bool × I) (g : B → Bool × J) (i : A) (j : B) :
    IsSign (expand M f g i j) := turn_sign _ (turn_sign _ (hs _ _))

lemma expand_transpose (M : Matrix I J ℝ) (f : A → Bool × I) (g : B → Bool × J) :
    (expand M f g).transpose = expand M.transpose g f := by
  ext i j
  exact turn_order _ _ _

lemma same_iff_label {M : Matrix I J ℝ} (hr : Reduced M.row) (f : A → Bool × I)
    {g : B → Bool × J} (hg : Covers g) (i j : A) :
    Same (expand M f g) i j ↔ (f i).2 = (f j).2 := by
  constructor
  · rintro ⟨s,h⟩
    have eq : f i = (s ^^ (f j).1,(f j).2) := by
      apply hr.unique
      intro k
      obtain ⟨b,eb⟩ := hg k
      change (g b).2 = k at eb
      have e : turn (f i).1 (turn (g b).1 (M (f i).2 (g b).2)) =
          turn s (turn (f j).1 (turn (g b).1 (M (f j).2 (g b).2))) := h b
      rw [eb,turn_product s,turn_order (f i).1,turn_order (s ^^ (f j).1)] at e
      have := congrArg (turn (g b).1) e
      rw [turn_twice,turn_twice] at this
      exact this
    have val := congrArg Prod.snd eq
    exact val
  · intro eq
    refine ⟨(f i).1 ^^ (f j).1,fun k => ?_⟩
    simp only [expand,Matrix.of_apply,eq,← turn_product,turn_twice]

section Rank

variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]

omit [Fintype I] in
lemma expand_le (M : Matrix I J ℝ) (f : A → Bool × I) (g : B → Bool × J) :
    (expand M f g).rank ≤ M.rank := by
  let F := Matrix.diagonal fun i => turn (f i).1 1
  let G := Matrix.diagonal fun j => turn (g j).1 1
  let N := M.submatrix (fun i => (f i).2) (fun j => (g j).2)
  have eq : expand M f g = F * N * G := by
    ext i j
    simp only [F,G,N,Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply,
      expand,Matrix.of_apply]
    cases (f i).1 <;> cases (g j).1 <;> simp [turn]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ G).trans ((Matrix.rank_mul_le_right F N).trans
    (M.rank_submatrix_le _ _))

lemma expand_rank (M : Matrix I J ℝ) {f : A → Bool × I} {g : B → Bool × J}
    (hf : Covers f) (hg : Covers g) : (expand M f g).rank = M.rank := by
  refine (expand_le M f g).antisymm ?_
  choose u hu using hf
  choose v hv using hg
  let F := fun i => ((f (u i)).1,u i)
  let G := fun j => ((g (v j)).1,v j)
  have back : expand (expand M f g) F G = M := by
    ext i j
    simp only [expand,Matrix.of_apply,F,G,hu,hv]
    rw [turn_order (g (v j)).1 (f (u i)).1,turn_twice,turn_twice]
  have bound := expand_le (expand M f g) F G
  rwa [back] at bound

lemma erase_labels {f : A → Bool × I} {g : B → Bool × J}
    (M : Matrix I J ℝ) (hf : Covers f) (hg : Covers g) (E : Finset I) :
    ((expand M f g).submatrix (Subtype.val : {i : A // (f i).2 ∉ E} → A) id).rank =
      (M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id).rank := by
  let F : {i : A // (f i).2 ∉ E} → Bool × ↥(Eᶜ : Finset I) :=
    fun i => ((f i).1,⟨(f i).2,mem_compl.mpr i.property⟩)
  have onto : Covers F := by
    intro y
    obtain ⟨i,eq⟩ := hf y.val
    change (f i).2 = y.val at eq
    have e : (f i).2 ∉ E := by rw [eq]; exact mem_compl.mp y.property
    exact ⟨⟨i,e⟩,Subtype.ext eq⟩
  let N := M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id
  have eq : (expand M f g).submatrix (Subtype.val : {i : A // (f i).2 ∉ E} → A) id =
      expand N F g := by ext i j; rfl
  rw [eq]
  exact expand_rank N onto hg

end Rank
end SignProjection.Labels
