module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.FrontParityTable
public import Review.BinaryProductProof.FrontParityIntegral

@[expose] public section

/-! # Equality in the rule for all sizes

An extremal binary matrix contains an actual triangular submatrix. No
initial choice of a triangle, an origin, or a representation by vectors
is assumed. In the graph description, the signs of rows and columns may
be chosen independently. Both lists include the empty set. -/

noncomputable section
namespace FiniteMath.Verification.ProductSizeEquality

def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

variable {m : ℕ} {I J : Type}

/-- Vertices in the order e are added either adjacent to every earlier
vertex or adjacent to none. -/
def Threshold (G : SimpleGraph (Fin m)) : Prop :=
  ∃ (e : Fin m ≃ Fin m) (U : Set (Fin m)), ∀ i j, e i < e j → (G.Adj i j ↔ e j ∈ U)

abbrev Cliques (G : SimpleGraph (Fin m)) := {C : Finset (Fin m) // G.IsClique ↑C}
abbrev Stable (G : SimpleGraph (Fin m)) := {D : Finset (Fin m) // G.IsIndepSet ↑D}

def incidence (G : SimpleGraph (Fin m)) : Matrix (Cliques G) (Stable G) ℝ :=
  Matrix.of fun C D => (C.val ∩ D.val).card

def Model (S : Matrix I J ℝ) (G : SimpleGraph (Fin m)) : Prop :=
  ∃ (x : I ≃ Cliques G) (y : J ≃ Stable G) (r : I → ℝ) (c : J → ℝ),
    (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
    ∀ i j, S i j = r i * c j * (1 - 2 * incidence G (x i) (y j))

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

variable [Fintype I] [Fintype J]

private theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

private theorem order {G : SimpleGraph (Fin m)}
    (t : SignProjection.Front.Threshold G) : Threshold G := by
  unfold SignProjection.Front.Threshold at t
  rw [Fintype.card_fin] at t
  exact t

/-- A triangular minor in the given entries, before any sign change. -/
theorem triangle (M : Matrix I J ℝ) (bits : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (rank : M.rank = m) (extreme : (Fintype.card I, Fintype.card J) ∈ front m) :
    ∃ (x : Fin m ↪ I) (y : Fin m ↪ J), (∀ i, M (x i) (y i) = 1) ∧
      ∀ i j, j < i → M (x i) (y j) = 0 := by
  rw [front_same] at extreme
  have e : SignProjection.Front.Parity.Extreme M m := ⟨bits,rows,cols,rank,extreme⟩
  exact e.triangle

#print axioms triangle

def integers (M : Matrix I J ℝ) : Matrix I J ℤ :=
  Matrix.of fun i j => if M i j = 0 then 0 else 1

/-- The selected columns form an integer basis with a unimodular minor. -/
theorem integer_basis (M : Matrix I J ℝ) (bits : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (rank : M.rank = m) (extreme : (Fintype.card I, Fintype.card J) ∈ front m) :
    ∃ (x : Fin m ↪ I) (y : Fin m ↪ J) (C : Matrix (Fin m) J ℤ),
      ((integers M).submatrix x y).det = 1 ∧ integers M = (integers M).submatrix id y * C := by
  rw [front_same] at extreme
  have e : SignProjection.Front.Parity.Extreme M m := ⟨bits,rows,cols,rank,extreme⟩
  exact e.integer_basis

#print axioms integer_basis

/-- Reading the same entries over any integral domain preserves the rank. -/
theorem every_domain (R : Type*) [CommRing R] [IsDomain R]
    (M : Matrix I J ℝ) (bits : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (rank : M.rank = m) (extreme : (Fintype.card I, Fintype.card J) ∈ front m) :
    (Matrix.of fun i j => if M i j = 0 then (0 : R) else 1).rank = m := by
  rw [front_same] at extreme
  have e : SignProjection.Front.Parity.Extreme M m := ⟨bits,rows,cols,rank,extreme⟩
  exact e.every_domain R

#print axioms every_domain

/-- Entrywise classification in Theorem S, for the original binary matrix. -/
theorem binary (M : Matrix I J ℝ) (bits : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (rank : M.rank = m) (extreme : (Fintype.card I, Fintype.card J) ∈ front m) :
    (∃ i, M.row i = 0) ∧ (∃ j, M.col j = 0) ∧
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ Model (Matrix.of fun i j => 1 - 2 * M i j) G := by
  rw [front_same] at extreme
  have e : SignProjection.Front.Parity.Extreme M m := ⟨bits,rows,cols,rank,extreme⟩
  obtain ⟨G,t,h⟩ := e.model
  exact ⟨e.zeroes.1,e.zeroes.2,G,order t,h⟩

#print axioms binary

/-- The same conclusion for any reduced matrix of signs. -/
theorem signs (S : Matrix I J ℝ) (hs : ∀ i j, S i j = 1 ∨ S i j = -1)
    (rows : Distinct S.row) (cols : Distinct S.col)
    (rank : S.rank = m+1) (extreme : (Fintype.card I, Fintype.card J) ∈ front m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ Model S G := by
  rw [front_same] at extreme
  obtain ⟨G,t,h⟩ := SignProjection.Front.Parity.sign_model hs rows cols rank extreme
  exact ⟨G,order t,h⟩

#print axioms signs

/-- Conversely the incidence matrix is binary, reduced in the binary sense
and has rank m. This part works for every graph. -/
theorem canonical (G : SimpleGraph (Fin m)) :
    (incidence G).rank = m ∧ (∀ i j, incidence G i j = 0 ∨ incidence G i j = 1) ∧
      Function.Injective (incidence G).row ∧ Function.Injective (incidence G).col := by
  exact ⟨SignProjection.Front.Parity.canonical_rank G,
    SignProjection.Front.Parity.canonical_bits G,
    SignProjection.Front.Parity.canonical_rows G,
    SignProjection.Front.Parity.canonical_cols G⟩

#print axioms canonical

end FiniteMath.Verification.ProductSizeEquality
