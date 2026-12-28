module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Review.SymmBiasProof.Signs

@[expose] public section

/-! # Symmetric sign matrices of low rank

Paper 11, Section 9.1. Rank is over the rationals. The parameter `exactRank` asks for rank
exactly `t` when it is true and for rank at most `t` otherwise. -/

noncomputable section
namespace FiniteMath.Verification.SymmBiasSigns
open Finset
open scoped Classical

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- Symmetric 0/1 matrices of order `n` and rank `t`, or at most `t`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

/-- The sign matrix of an array of bits, `1` for true and `-1` for false. -/
def signs {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else -1

/-- Symmetric sign matrices of order `n` and rank `t`, or at most `t`. With `plus`, every
diagonal entry is `1`. -/
def signFamily (n t : ℕ) (plus exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => ((∀ i j, X i j = X j i) ∧ (plus = true → ∀ i, X i i = true)) ∧
    if exactRank then (signs X).rank = t else (signs X).rank ≤ t

/-- The two identities of Section 9.1: a free sign diagonal gives `2^n N(n-1, t-1)`, a
diagonal of ones gives `2^(n-1) N₀(n-1, t-1)`, for both rank relations. -/
theorem sign_identities (n t : ℕ) (exactRank : Bool) (h1 : 1 ≤ t) (hn : t ≤ n) :
    (signFamily n t false exactRank).card = 2^n * (family (n-1) (t-1) false exactRank).card ∧
    (signFamily n t true exactRank).card = 2^(n-1) * (family (n-1) (t-1) true exactRank).card := by
  exact FiniteMath.SymmBias.sign_identities n t exactRank h1 hn

end FiniteMath.Verification.SymmBiasSigns
