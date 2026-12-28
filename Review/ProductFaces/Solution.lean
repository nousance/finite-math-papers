module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.SlabClass

@[expose] public section

/-! # Vertex and facet counts of two-level tables

Columns are directions, and P marks those with two facets. Faces of paired
directions have full hyperplane rank. We write l for the level of the sign
bound on the larger of two parallel facets. -/

noncomputable section
namespace FiniteMath.Verification.ProductFaces

open Finset
open scoped Classical

abbrev Point (s k : ℕ) := (Fin s → Bool) ⊕ (Fin k × Bool)
abbrev Test (s k : ℕ) := (Fin s × Bool) × (Fin k → Bool)

def sign (b : Bool) : ℝ := if b then -1 else 1

def pairing {s k : ℕ} (x : Point s k) (y : Test s k) : ℝ :=
  match x with
  | .inl v => sign (v y.1.1) * sign y.1.2
  | .inr e => sign e.2 * sign (y.2 e.1)

variable {I J : Type}

def SameTable (M : I → J → ℝ) (s k : ℕ) : Prop :=
  ∃ (u : Point s k ≃ I) (v : Test s k ≃ J), ∀ x y, M (u x) (v y) = pairing x y

def Model (M : I → J → ℝ) (s k : ℕ) : Prop :=
  SameTable M s k ∨ SameTable (fun j i => M i j) s k

def Extremal (M : Matrix I J ℝ) (s k : ℕ) : Prop :=
  let T := fun (i : Bool × I) (j : Bool × J) => sign i.1 * (sign j.1 * M i.2 j.2)
  Model T s k ∨ (s = 4 ∧ k = 1 ∧ Model T 3 2)

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def augment (M : Matrix I J ℝ) : Matrix I (Option J) ℝ :=
  Matrix.of fun i j => j.elim 1 (M i)

abbrev Side (M : Matrix I J ℝ) (j : J) (b : Bool) :=
  {i : I // M i j = sign b}

def face (M : Matrix I J ℝ) (j : J) (b : Bool) : Matrix (Side M j b) J ℝ :=
  M.submatrix Subtype.val id

variable [Fintype I] [Fintype J]

def Table (M : Matrix I J ℝ) (P : Finset J) (d : ℕ) : Prop :=
  1 ≤ d ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧ Function.Injective M.row ∧ Distinct M.col ∧
  (∀ j b, Nonempty (Side M j b)) ∧ (augment M).rank = d+1 ∧
  ∀ j ∈ P, ∀ b, (face M j b).rank = d

def Eligible (d l v f : ℕ) : Prop :=
  l < d ∧ (l = 0 ∨ ((d-l+1)*2^l < v ∧ (d-l+1)*2^l < f))

def value (d l : ℕ) := (d-l)*(2^(d-l-1)+l)*2^l

variable {M : Matrix I J ℝ} {P : Finset J} {d l : ℕ}

/-- The larger side of each paired direction already controls the product.
With no pair, adjoining a constant column gives a strict improvement. -/
theorem losses (table : Table M P d)
    (test : Eligible d l (Fintype.card I) (Fintype.card J+P.card)) :
    (∀ j ∈ P, ∀ b, Fintype.card I ≤ 2*Fintype.card (Side M j b) →
      Fintype.card (Side M j b) * Fintype.card J ≤ value d l) ∧
    (P = ∅ → Fintype.card I * (Fintype.card J+1) ≤ value (d+1) l ∧
      value (d+1) l ≤ 4*value d l) := by
  obtain ⟨dp,sg,hr,hc,hb,r,s⟩ := table
  have T : SignProjection.Slab.Table M P d := ⟨dp,sg,hr,hc,hb,r,s⟩
  refine ⟨fun _ hj b h => T.side test hj b h,fun e => ?_⟩
  rw [e,card_empty,Nat.add_zero] at test
  exact T.alone test

#print axioms losses

/-- Equality forces pairing, balance and an antipodal row for every row. -/
theorem facets (table : Table M P d)
    (test : Eligible d l (Fintype.card I) (Fintype.card J+P.card)) :
    Fintype.card I * (Fintype.card J+P.card) ≤ 4*value d l ∧
    (Fintype.card I * (Fintype.card J+P.card) = 4*value d l →
      P = univ ∧ (∀ j, 2*Fintype.card (Side M j false) = Fintype.card I) ∧
        ∀ i, ∃ t, ∀ j, M t j = -M i j) := by
  obtain ⟨dp,sg,hr,hc,hb,r,s⟩ := table
  have T : SignProjection.Slab.Table M P d := ⟨dp,sg,hr,hc,hb,r,s⟩
  exact ⟨(T.sharp test).1,T.equality test⟩

#print axioms facets

/-- The doubled table of any side of an extremal table of dimension
at least two is canonical, including the extra option in dimension five. -/
theorem shape (table : Table M P d) (two : 2 ≤ d)
    (test : Eligible d l (Fintype.card I) (Fintype.card J+P.card))
    (eq : Fintype.card I * (Fintype.card J+P.card) = 4*value d l) (j : J) (b : Bool) :
    Extremal (face M j b) (d-l) l := by
  obtain ⟨dp,sg,hr,hc,hb,r,s⟩ := table
  have T : SignProjection.Slab.Table M P d := ⟨dp,sg,hr,hc,hb,r,s⟩
  exact T.shape two test eq j b

#print axioms shape

end FiniteMath.Verification.ProductFaces
