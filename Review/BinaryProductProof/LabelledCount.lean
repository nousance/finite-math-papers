module

public import Review.BinaryProductProof.AssignmentUpper

@[expose] public section

/-!
# Finite counts of labelled sign matrices

Fix a list containing every row type, and another containing every
column type. All subsequent labels can be filled independently.
Looking at their values against the two lists recovers those choices.
-/

noncomputable section
namespace SignProjection.Labels
open scoped Classical

variable {I J : Type} {m n k r l t : ℕ} {M : Matrix I J ℝ}

lemma labels [Fintype I] (pos : 0 < Fintype.card I) (size : Fintype.card I ≤ k) :
    ∃ u : Fin k → I, Function.Surjective u := by
  have : Nonempty I := Fintype.card_pos_iff.mp pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin k) by rwa [Fintype.card_fin])
  exact ⟨Function.invFun e,fun i => ⟨e i,Function.leftInverse_invFun e.injective i⟩⟩

def seeded (u : Fin k → I) (f : Fin m → Bool × I) :=
  Fin.append (fun i => (false,u i)) f

lemma seeded_covers {u : Fin k → I} (hu : Function.Surjective u) (f : Fin m → Bool × I) :
    Covers (seeded u f) := by
  intro i
  obtain ⟨j,rfl⟩ := hu i
  exact ⟨Fin.castAdd m j, by simp [seeded]⟩

def fill (M : Matrix I J ℝ) (u : Fin k → I) (v : Fin k → J)
    (p : (Fin m → Bool × I) × (Fin n → Bool × J)) :=
  expand M (seeded u p.1) (seeded v p.2)

lemma fill_injective (row : Reduced M.row) (col : Reduced M.col)
    {u : Fin k → I} {v : Fin k → J} (hu : Function.Surjective u) (hv : Function.Surjective v) :
    Function.Injective (fill (m:=m) (n:=n) M u v) := by
  intro p q eq
  apply Prod.ext
  · funext i
    apply row.unique
    intro j
    obtain ⟨b,rfl⟩ := hv j
    have e := congrArg (fun X => X (Fin.natAdd k i) (Fin.castAdd n b)) eq
    simp only [fill,seeded,expand,Matrix.of_apply,Fin.append_left,Fin.append_right] at e
    exact e
  · funext j
    apply col.unique
    intro i
    obtain ⟨a,rfl⟩ := hu i
    have e := congrArg (fun X => X (Fin.castAdd m a) (Fin.natAdd k j)) eq
    simp only [fill,seeded,expand,Matrix.of_apply,Fin.append_left,Fin.append_right] at e
    exact e

lemma free_choices [Fintype I] [Fintype J] (p : Eligible M r l)
    (a : Fintype.card I ≤ k) (b : Fintype.card J ≤ k)
    {S : Set (Matrix (Fin (k+m)) (Fin (k+n)) ℝ)} (fin : S.Finite)
    (incl : ∀ X ∈ population (k+m) (k+n) r l,
      count X = Fintype.card I → count X.transpose = Fintype.card J → X ∈ S) :
    (2*Fintype.card I)^m * (2*Fintype.card J)^n ≤ S.ncard := by
  obtain ⟨u,hu⟩ := labels (Nat.zero_lt_of_lt p.rows) a
  obtain ⟨v,hv⟩ := labels (Nat.zero_lt_of_lt p.cols) b
  have subset : Set.range (fill (m:=m) (n:=n) M u v) ⊆ S := by
    rintro _ ⟨x,rfl⟩
    have hf := seeded_covers hu x.1
    have hg := seeded_covers hv x.2
    refine incl _ (p.qualifies hf hg) (observed_size p.row hf hg) ?_
    rw [fill,expand_transpose]
    exact observed_size p.col hg hf
  have h := Set.ncard_le_ncard subset fin
  rw [Set.ncard_range_of_injective (fill_injective p.row p.col hu hv),Nat.card_eq_fintype_card] at h
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

theorem family_lower [Fintype I] [Fintype J] (p : Eligible M r l)
    (order : n ≤ m) (large : cap r ≤ n)
    {S : Set (Matrix (Fin m) (Fin n) ℝ)} (fin : S.Finite)
    (incl : ∀ X ∈ population m n r l,
      count X = Fintype.card I → count X.transpose = Fintype.card J → X ∈ S) :
    2^(m+n)*weight m n (Fintype.card I) (Fintype.card J) ≤ (2*cap r)^(2*cap r)*S.ncard := by
  obtain ⟨a,b,_⟩ := p.sizes
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (large.trans order)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  have free := free_choices p a b fin incl
  have price := Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 a) (cap r))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 b) (cap r))
  change _ ≤ (2*cap r)^cap r * (2*cap r)^cap r at price
  rw [← pow_add,← two_mul] at price
  refine le_trans ?_ (Nat.mul_le_mul price free)
  rw [weight]
  simp only [pow_add,mul_pow]
  exact le_of_eq (by ring)

theorem assignment_lower (size : 6 ≤ r) (lev : Level l t) (order : n ≤ m) (large : cap r ≤ n) :
    mainTerm m n r t ≤ (2*cap r)^(2*cap r)*(population m n r l).ncard := by
  have pos : 0 < n := lt_of_lt_of_le (by unfold cap; positivity) large
  have fin := (assignment_upper size lev order pos).1
  obtain ⟨I,J,fi,fj,M,p,eq⟩ := (optimum m n r l t size lev (by omega) order).1
  rw [mainTerm,eq]
  exact family_lower p order large fin (fun _ h _ _ => h)

theorem labelled_count (size : 6 ≤ r) (lev : Level l t) (order : n ≤ m) (large : cap r ≤ n) :
    (population m n r l).Finite ∧
    mainTerm m n r t ≤ (2*cap r)^(2*cap r)*(population m n r l).ncard ∧
    (population m n r l).ncard ≤ (cap r+1)^2*2^(r*cap r)*mainTerm m n r t := by
  have pos : 0 < n := lt_of_lt_of_le (by unfold cap; positivity) large
  obtain ⟨fin,up⟩ := assignment_upper size lev order pos
  exact ⟨fin,assignment_lower size lev order large,up⟩

end SignProjection.Labels
