module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.MoreZero

@[expose] public section

/-! # The sign formulation and equality, without a size test at level zero

Sign matrices whose rows, and whose columns, are distinct up to sign. The rank is at most
`s + k`. Level zero has no condition on the two sizes. Both orientations of each row and
column are kept in the tables. -/

noncomputable section
namespace FiniteMath.Verification.ProductZero

/-- The points of the model `M(s,k)` with both signs: words, and isolated units. -/
abbrev Point (s k : ℕ) := (Fin s → Bool) ⊕ (Fin k × Bool)

/-- The forms of the model with both signs: a signed letter, and a sign at each unit. -/
abbrev Test (s k : ℕ) := (Fin s × Bool) × (Fin k → Bool)

def sign (b : Bool) : ℝ := if b then -1 else 1

def pairing {s k : ℕ} (x : Point s k) (y : Test s k) : ℝ :=
  match x with
  | .inl v => sign (v y.1.1) * sign y.1.2
  | .inr e => sign e.2 * sign (y.2 e.1)

variable {I J : Type}

def SameTable (M : I → J → ℝ) (s k : ℕ) : Prop :=
  ∃ (u : Point s k ≃ I) (v : Test s k ≃ J), ∀ x y, M (u x) (v y) = pairing x y

/-- The model, or its transpose. -/
def Model (M : I → J → ℝ) (s k : ℕ) : Prop :=
  SameTable M s k ∨ SameTable (fun j i => M i j) s k

/-- With both signs of each row and column, the matrix is the model, or the alternative
at `(4,1)`. -/
def Extremal (M : Matrix I J ℝ) (s k : ℕ) : Prop :=
  let T := fun (i : Bool × I) (j : Bool × J) => sign i.1 * (sign j.1 * M i.2 j.2)
  Model T s k ∨ (s = 4 ∧ k = 1 ∧ Model T 3 2)

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

/-- The size test for two numbers, doubled. Level zero needs no test. -/
def Eligible (s k a b : ℕ) : Prop := k = 0 ∨ ((s+1)*2^k < 2*a ∧ (s+1)*2^k < 2*b)

/-- The bound for sign matrices at every level. -/
theorem bound [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (sgn : ∀ i j, M i j = 1 ∨ M i j = -1) (rows : Distinct M.row) (cols : Distinct M.col)
    (s k : ℕ) (hs : 1 ≤ s) (rank : M.rank ≤ s+k)
    (test : Eligible s k (Fintype.card I) (Fintype.card J)) :
    Fintype.card I * Fintype.card J ≤ s*(2^(s-1)+k)*2^k := by
  exact SignProjection.Model.all_bound M sgn rows cols hs rank test

#print axioms bound

/-- Equality at every level. At level zero it holds only for the model `M(s,0)`. -/
theorem equality [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (sgn : ∀ i j, M i j = 1 ∨ M i j = -1) (rows : Distinct M.row) (cols : Distinct M.col)
    (s k : ℕ) (hs : 1 ≤ s) (rank : M.rank ≤ s+k)
    (test : Eligible s k (Fintype.card I) (Fintype.card J)) :
    Fintype.card I * Fintype.card J = s*(2^(s-1)+k)*2^k ↔ Extremal M s k := by
  exact SignProjection.Model.all_sign M sgn rows cols hs rank test

#print axioms equality

/-- At level zero equality is a condition on the two sizes only. -/
theorem sizes [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (sgn : ∀ i j, M i j = 1 ∨ M i j = -1) (rows : Distinct M.row) (cols : Distinct M.col)
    (s : ℕ) (hs : 1 ≤ s) (rank : M.rank ≤ s) :
    Fintype.card I * Fintype.card J = s*2^(s-1) ↔
      (Fintype.card I = 2^(s-1) ∧ Fintype.card J = s) ∨
      (Fintype.card I = s ∧ Fintype.card J = 2^(s-1)) := by
  exact SignProjection.Model.zero_sizes M sgn rows cols hs rank

#print axioms sizes

/-- Equality for spanning sets, again without a test at level zero. -/
theorem sets {d : ℕ} (A B : Set (Fin d → ℝ))
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1)
    (k : ℕ) (hk : k ≤ d) (test : Eligible (d-k+1) k A.ncard B.ncard) :
    A.ncard * B.ncard = (2^(d-k)+k)*2^k*(d-k+1) ↔
      0 ∈ A ∧ 0 ∈ B ∧
      Extremal (Matrix.of fun (u : A) (v : B) => 1 - 2*(u.val ⬝ᵥ v.val)) (d-k+1) k := by
  have e : 2^k*(d-k+2) = (d-k+1+1)*2^k := Nat.mul_comm _ _
  refine SignProjection.Origin.set_equality ⟨ha, hb, pairs⟩ ⟨hk, ?_⟩
  rw [e]
  exact test

#print axioms sets

/-- The converse. Choose any row and any column of the model, with signs so that their
common entry is one, and keep the rows and columns that are positive there. The table is then
`1 - 2 (x ⬝ y)` for two spanning sets in dimension `s + k - 1`. The chosen row and column
are the origins, and the product of the sizes is the bound. -/
theorem converse {d s k : ℕ} (hs : 1 ≤ s) (dim : d + 1 = s + k)
    (p : Point s k) (t : Test s k) (one : pairing p t = 1) :
    ∃ (f : Point s k → Fin d → ℝ) (g : Test s k → Fin d → ℝ) (A B : Set (Fin d → ℝ)),
      A = f '' {x | pairing x t = 1} ∧ B = g '' {y | pairing p y = 1} ∧
      Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧
      (∀ x y, pairing x t = 1 → pairing p y = 1 → pairing x y = 1 - 2*(f x ⬝ᵥ g y)) ∧
      f p = 0 ∧ g t = 0 ∧ A.ncard = 2^(s-1)+k ∧ B.ncard = s*2^k := by
  exact SignProjection.Origin.pivot hs dim p t one

#print axioms converse

end FiniteMath.Verification.ProductZero
