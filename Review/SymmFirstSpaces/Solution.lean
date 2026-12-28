module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmFirstProof.Spaces

@[expose] public section

/-! # Linear spaces of symmetric matrices of bounded rank, and linear containers

Paper 11, Proposition 2.2 and Lemma 2.3. The dimension bound of Meshulam and of Loewy and Radwan
for linear spaces, and its version for affine spaces, are cited in the paper and are hypotheses here. -/

noncomputable section
namespace FiniteMath.Verification.SymmFirstSpaces
open Finset Module
open scoped Classical

/-- The bound `max (C(2a+1,2), C(a+1,2) + a(n-a))`. -/
def meshulamBound (n a : ℕ) : ℕ := max ((2*a+1).choose 2) ((a+1).choose 2 + a*(n-a))

/-- The cited theorem for linear spaces: Theorem 1.2 of de Seguins Pazzis, real case. -/
def LinearMeshulam : Prop :=
  ∀ (n a : ℕ), 2*a ≤ n → ∀ W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
    (∀ M ∈ W, (∀ i j, M i j = M j i) ∧ M.rank ≤ 2*a) → finrank ℝ W ≤ meshulamBound n a

/-- The cited theorem for affine spaces: Theorem 1.4 of de Seguins Pazzis, real case. -/
def AffineMeshulam : Prop :=
  ∀ (n a : ℕ), 2*a < n → ∀ L : AffineSubspace ℝ (Matrix (Fin n) (Fin n) ℝ),
    (∀ M ∈ L, (∀ i j, M i j = M j i) ∧ M.rank ≤ 2*a) → finrank ℝ L.direction ≤ meshulamBound n a

/-- Symmetric matrices supported on the principal block of the first `2a` indices. -/
def blockSpace (n a : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | (∀ i j, M i j = M j i) ∧ ∀ i j : Fin n, ¬ ((i:ℕ) < 2*a ∧ (j:ℕ) < 2*a) → M i j = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun i j => by simp [ha.1 i j, hb.1 i j],
    fun i j h => by simp [ha.2 i j h, hb.2 i j h]⟩
  smul_mem' := fun c a ha => ⟨fun i j => by simp [ha.1 i j], fun i j h => by simp [ha.2 i j h]⟩

/-- Symmetric matrices vanishing on the principal block of the last `n-a` indices. -/
def crossSpace (n a : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | (∀ i j, M i j = M j i) ∧ ∀ i j : Fin n, a ≤ (i:ℕ) → a ≤ (j:ℕ) → M i j = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun i j => by simp [ha.1 i j, hb.1 i j],
    fun i j h h' => by simp [ha.2 i j h h', hb.2 i j h h']⟩
  smul_mem' := fun c a ha => ⟨fun i j => by simp [ha.1 i j], fun i j h h' => by simp [ha.2 i j h h']⟩

/-- The 0/1 matrix of a table over a field. -/
def entries (K : Type) [Field K] {n : ℕ} (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if X i j then 1 else 0

theorem block_eq (n a : ℕ) : blockSpace n a =
    FiniteMath.SymmFirst.supported n fun z => ∀ i ∈ z, (i:ℕ) < 2*a := by
  ext M
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]

theorem cross_eq (n a : ℕ) : crossSpace n a =
    FiniteMath.SymmFirst.supported n fun z => ∃ i ∈ z, (i:ℕ) < a := by
  ext M
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  have : (¬ ∃ k ∈ s(i,j), (k:ℕ) < a) ↔ (a ≤ (i:ℕ) ∧ a ≤ (j:ℕ)) := by
    simp only [Sym2.mem_iff, not_exists, not_and, not_lt, forall_eq_or_imp, forall_eq]
  rw [this, and_imp]

/-- Proposition 2.2: the two constructions have rank at most `2a` and the displayed dimensions
(proved here), so the larger attains the cited bound. -/
theorem bounded_rank_spaces (n a : ℕ) (h : 2*a ≤ n) :
    (∀ M ∈ blockSpace n a, (∀ i j, M i j = M j i) ∧ M.rank ≤ 2*a) ∧
    (∀ M ∈ crossSpace n a, (∀ i j, M i j = M j i) ∧ M.rank ≤ 2*a) ∧
    finrank ℝ (blockSpace n a) = (2*a+1).choose 2 ∧
    finrank ℝ (crossSpace n a) = (a+1).choose 2 + a*(n-a) ∧
    (LinearMeshulam → IsGreatest {k : ℕ | ∃ W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
      (∀ M ∈ W, (∀ i j, M i j = M j i) ∧ M.rank ≤ 2*a) ∧ finrank ℝ W = k} (meshulamBound n a)) := by
  have r1 : ∀ M ∈ blockSpace n a, (∀ i j, M i j = M j i) ∧ M.rank ≤ 2*a := fun M hM =>
    ⟨hM.1, FiniteMath.SymmFirst.block_rank M (block_eq n a ▸ hM)⟩
  have r2 : ∀ M ∈ crossSpace n a, (∀ i j, M i j = M j i) ∧ M.rank ≤ 2*a := fun M hM =>
    ⟨hM.1, FiniteMath.SymmFirst.cross_rank M (cross_eq n a ▸ hM)⟩
  have d1 : finrank ℝ (blockSpace n a) = (2*a+1).choose 2 := by
    rw [block_eq]; exact FiniteMath.SymmFirst.block_dim h
  have d2 : finrank ℝ (crossSpace n a) = (a+1).choose 2 + a*(n-a) := by
    rw [cross_eq]; exact FiniteMath.SymmFirst.cross_dim (by omega)
  refine ⟨r1, r2, d1, d2, fun hL => ⟨?_, ?_⟩⟩
  · unfold meshulamBound
    rcases le_total ((a+1).choose 2 + a*(n-a)) ((2*a+1).choose 2) with h' | h'
    · rw [max_eq_left h']; exact ⟨_, r1, d1⟩
    · rw [max_eq_right h']; exact ⟨_, r2, d2⟩
  · rintro k ⟨W, hW, rfl⟩
    exact hL n a h W hW

/-- Lemma 2.3. Every symmetric 0/1 matrix of rational rank at most `t` lies in a member of the
finite family `Ls`. The second part uses the cited bound for affine spaces at even rank `2a < n`. -/
theorem linear_containers (n t : ℕ) (Ls : Finset (AffineSubspace ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (hsym : ∀ L ∈ Ls, ∀ M ∈ L, ∀ i j, M i j = M j i)
    (hL : ∀ X : Fin n → Fin n → Bool, (∀ i j, X i j = X j i) → (entries ℚ X).rank ≤ t →
      ∃ L ∈ Ls, entries ℝ X ∈ L) :
    Real.logb 2 (((univ : Finset (Fin n → Fin n → Bool)).filter fun X =>
        (∀ i j, X i j = X j i) ∧ (entries ℚ X).rank ≤ t).card : ℝ) ≤
      Real.logb 2 Ls.card + (Ls.sup fun L => finrank ℝ L.direction : ℕ) ∧
    (AffineMeshulam → ∀ a : ℕ, 2*a < n → (∀ L ∈ Ls, ∀ M ∈ L, M.rank ≤ 2*a) →
      (Ls.sup fun L => finrank ℝ L.direction) ≤ meshulamBound n a) := by
  refine ⟨FiniteMath.SymmFirst.containers n t Ls hL, fun hA a ha hr => ?_⟩
  exact Finset.sup_le fun L h => hA n a ha L fun M hM => ⟨hsym L h M hM, hr L h M hM⟩

end FiniteMath.Verification.SymmFirstSpaces
