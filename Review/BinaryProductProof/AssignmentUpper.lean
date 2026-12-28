module

public import Review.BinaryProductProof.Representatives

@[expose] public section

/-!
# A finite upper bound on the number of labelled sign matrices

For given type counts a and b, store the reduced sign table and
one choice of signed type for each label. In the resulting bound
the cost of the table depends only on rank.
-/

noncomputable section
namespace SignProjection.Labels
open Finset
open scoped Classical

def population (m n r l : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | Qualifies X r l}

def cap (r : ℕ) := 2^(r-1)
def mainTerm (m n r t : ℕ) := 2^(m+n)*score m n r t

abbrev Code (m n a b : ℕ) :=
  (Fin a → Fin b → Bool) × (Fin m → Bool × Fin a) × (Fin n → Bool × Fin b)

variable {m n a b r l t : ℕ}

def decode (c : Code m n a b) : Matrix (Fin m) (Fin n) ℝ :=
  expand (Matrix.of fun i j => turn (c.1 i j) 1) c.2.1 c.2.2

def pool (m n a b : ℕ) := (univ : Finset (Code m n a b)).image decode

lemma pool_size (m n a b : ℕ) :
    #(pool m n a b) ≤ 2^(a*b)* (2^(m+n)*weight m n a b) := by
  apply card_image_le.trans
  simp only [card_univ,Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,weight,mul_pow,← pow_mul,pow_add]
  rw [Nat.mul_comm b a]
  exact le_of_eq (by ring)

lemma record {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}
    (hs : ∀ i j, IsSign (M i j)) (f : Fin m → Bool × I) (g : Fin n → Bool × J) :
    expand M f g ∈ pool m n (Fintype.card I) (Fintype.card J) := by
  let x := Fintype.equivFin I
  let y := Fintype.equivFin J
  let code : Code m n (Fintype.card I) (Fintype.card J) :=
    (fun i j => decide (M (x.symm i) (y.symm j) = -1),
      fun i => ((f i).1,x (f i).2),fun j => ((g j).1,y (g j).2))
  refine mem_image.mpr ⟨code,mem_univ _,?_⟩
  ext i j
  simp only [code,decode,expand,Matrix.of_apply,Equiv.symm_apply_apply]
  rcases hs (f i).2 (g j).2 with e|e <;> norm_num [turn,e]

def allowed (m n r w a b : ℕ) : Finset (Matrix (Fin m) (Fin n) ℝ) :=
  if a*b ≤ r*cap r ∧ weight m n a b ≤ w then pool m n a b else ∅

lemma allowed_size (m n r w a b : ℕ) :
    #(allowed m n r w a b) ≤ 2^(r*cap r)*(2^(m+n)*w) := by
  unfold allowed
  split
  next ok =>
    exact (pool_size _ _ _ _).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ok.1) (Nat.mul_le_mul_left _ ok.2))
  next => simp

def possibilities (m n r w : ℕ) :=
  (range (cap r+1)).biUnion fun a =>
    (range (cap r+1)).biUnion fun b => allowed m n r w a b

lemma possibilities_size (m n r w : ℕ) :
    #(possibilities m n r w) ≤ (cap r+1)^2*2^(r*cap r)*(2^(m+n)*w) := by
  have h := card_biUnion_le_card_mul (range (cap r+1))
    (fun a => (range (cap r+1)).biUnion fun b => allowed m n r w a b)
    (#(range (cap r+1))*(2^(r*cap r)*(2^(m+n)*w))) (fun a _ =>
      card_biUnion_le_card_mul _ _ _ (fun b _ => allowed_size m n r w a b))
  rw [card_range] at h
  unfold possibilities
  convert h using 1
  ring

theorem assignment_limit {S : Set (Matrix (Fin m) (Fin n) ℝ)} {w : ℕ}
    (pm : 0 < m) (pn : 0 < n) (valid : S ⊆ population m n r l)
    (limit : ∀ X ∈ S, weight m n (count X) (count X.transpose) ≤ w) :
    S.Finite ∧ S.ncard ≤ (cap r+1)^2*2^(r*cap r)*(2^(m+n)*w) := by
  have : Nonempty (Fin m) := ⟨⟨0,pm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,pn⟩⟩
  have subset : S ⊆ (possibilities m n r w : Set (Matrix (Fin m) (Fin n) ℝ)) := by
    intro X h
    have p := (show Qualifies X r l from valid h).eligible
    obtain ⟨a,b,ab⟩ := p.sizes
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le a),
      mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le b),?_⟩⟩
    rw [allowed,ite_eq_left ⟨ab,limit X h⟩]
    have u := record p.sign (chosen X) (chosen X.transpose)
    rw [reproduce] at u
    exact u
  have fin := (possibilities m n r w).finite_toSet
  have b := Set.ncard_le_ncard subset fin
  rw [Set.ncard_coe_finset] at b
  exact ⟨fin.subset subset,b.trans (possibilities_size m n r w)⟩

theorem assignment_upper (size : 6 ≤ r) (lev : Level l t) (order : n ≤ m) (pos : 0 < n) :
    (population m n r l).Finite ∧ (population m n r l).ncard ≤
      (cap r+1)^2*2^(r*cap r)*mainTerm m n r t := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  exact assignment_limit (by omega) pos (Set.Subset.rfl (s:=population m n r l))
    fun _ h => (Qualifies.eligible h).bound size lev (by omega) order

end SignProjection.Labels
