module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.BinaryEquality

@[expose] public section

/-! # Equality in the hierarchy

Keep both orientations. A table has the displayed form only if there
are actual bijections of the two index sets preserving every entry. -/

noncomputable section
namespace FiniteMath.Verification.ProductEquality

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

theorem signs [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (sgn : ∀ i j, M i j = 1 ∨ M i j = -1) (rows : Distinct M.row) (cols : Distinct M.col)
    (s k : ℕ) (hs : 1 ≤ s) (rank : M.rank ≤ s+k)
    (a : (s+1)*2^k < 2*Fintype.card I) (b : (s+1)*2^k < 2*Fintype.card J) :
    Fintype.card I * Fintype.card J = s*(2^(s-1)+k)*2^k ↔ Extremal M s k := by
  exact ⟨SignProjection.Model.equality_sign M sgn rows cols hs rank a b,
    SignProjection.Model.product_of_classified (M := SignProjection.Model.signedTable M) hs⟩

#print axioms signs

/-- This concerns the actual dot products of arbitrary spanning sets. -/
theorem binary {d : ℕ} (A B : Set (Fin d → ℝ))
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1)
    (k : ℕ) (hk : k ≤ d)
    (a : 2^k*(d-k+2) < 2*A.ncard) (b : 2^k*(d-k+2) < 2*B.ncard) :
    A.ncard * B.ncard = (2^(d-k)+k)*2^k*(d-k+1) ↔
      0 ∈ A ∧ 0 ∈ B ∧
      Extremal (Matrix.of fun (u : A) (v : B) => 1 - 2*(u.val ⬝ᵥ v.val)) (d-k+1) k := by
  exact SignProjection.Model.binary_equality A B ha hb pairs k hk a b

#print axioms binary

end FiniteMath.Verification.ProductEquality
