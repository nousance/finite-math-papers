module

public import FiniteMath.FiniteLaw.JSSLower

@[expose] public section

/-!
# Dominant row and column events

The scalar set G is an explicit parameter. In the intended application it
is the finite group of nonzero scalars preserving the fixed entry law.
The union predicates allow any anchor; canonical enumeration can use the
least row. This file proves that these events imply the requested corank.
-/

namespace JSS.Multiplicity

open Finset Matrix
open scoped Classical
noncomputable section

variable {F : Type*} [Field F] {n k : ℕ}

/-- Some k rows vanish. -/
def zeroRows (k : ℕ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j, X i j = 0

/-- Some k+1 rows form one proportional group with allowed nonzero scalars,
normalized to multiplier one at the anchor. -/
def proportionalRows (G : Set F) (k : ℕ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ S : Finset (Fin n), S.card = k + 1 ∧
    ∃ r ∈ S, ∃ g : Fin n → F, g r = 1 ∧
      (∀ i ∈ S, g i ≠ 0 ∧ g i ∈ G) ∧
      ∀ i ∈ S, ∀ j, X i j = g i * X r j

def rowDominant (G : Set F) (k : ℕ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  zeroRows k X ∨ proportionalRows G k X

/-- The zero/proportional events in either orientation. -/
def dominant (G : Set F) (k : ℕ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  rowDominant G k X ∨ rowDominant G k Xᵀ

theorem dominant_transpose (G : Set F) (k : ℕ) (X : Matrix (Fin n) (Fin n) F) :
    dominant G k Xᵀ ↔ dominant G k X := by
  simp only [dominant, transpose_transpose, or_comm]

theorem dominant_of_zeroRows {G : Set F} {X : Matrix (Fin n) (Fin n) F}
    (h : zeroRows k X) : dominant G k X := Or.inl (Or.inl h)

theorem dominant_of_proportionalRows {G : Set F} {X : Matrix (Fin n) (Fin n) F}
    (h : proportionalRows G k X) : dominant G k X := Or.inl (Or.inr h)

/-- A terminal description may supply more zero rows than are needed. -/
theorem zeroRows_of_le_card {X : Matrix (Fin n) (Fin n) F} (S : Finset (Fin n))
    (hk : k ≤ S.card) (hz : ∀ i ∈ S, ∀ j, X i j = 0) : zeroRows k X := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hk
  exact ⟨T, hT, fun i hi => hz i (hTS hi)⟩

/-- Rows can be deleted when each is zero or a scalar multiple of a surviving row. -/
theorem rank_delete_scalar_rows (X : Matrix (Fin n) (Fin n) F) (S : Finset (Fin n))
    (h : ∀ i ∈ S, X.row i = 0 ∨ ∃ j ∉ S, ∃ c : F, X.row i = c • X.row j) :
    X.rank + S.card ≤ n := by
  let b : {i : Fin n // i ∉ S} → Fin n → F := fun i => X.row i
  have hspan : Submodule.span F (Set.range X.row) ≤ Submodule.span F (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ S
    · rcases h i hi with hz | ⟨j, hj, c, he⟩
      · rw [hz]
        exact Submodule.zero_mem _
      · rw [he]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [← finrank_span_range_row]
  have hc : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ S), Fintype.card_fin, Fintype.card_coe]
  have hdim := (Submodule.finrank_mono hspan).trans (finrank_range_le_card b)
  have hs : S.card ≤ n := by simpa using S.card_le_univ
  omega

theorem zeroRows_rank {X : Matrix (Fin n) (Fin n) F} (h : zeroRows k X) :
    X.rank + k ≤ n := by
  obtain ⟨S, hS, hz⟩ := h
  rw [← hS]
  exact JSS.rank_delete_rows X S (fun i hi => Or.inl (funext (hz i hi)))

theorem proportionalRows_rank {G : Set F} {X : Matrix (Fin n) (Fin n) F}
    (h : proportionalRows G k X) : X.rank + k ≤ n := by
  obtain ⟨S, hS, r, hr, g, _hgr, _hg, hX⟩ := h
  have hdel := rank_delete_scalar_rows X (S.erase r) (by
    intro i hi
    refine Or.inr ⟨r, by simp, g i, ?_⟩
    funext j
    exact hX i (mem_of_mem_erase hi) j)
  simpa [card_erase_of_mem hr, hS] using hdel

/-- Every dominant event is contained in the actual corank tail. -/
theorem dominant_rank {G : Set F} {X : Matrix (Fin n) (Fin n) F}
    (h : dominant G k X) : X.rank + k ≤ n := by
  rcases h with (hz | hp) | (hz | hp)
  · exact zeroRows_rank hz
  · exact proportionalRows_rank hp
  · simpa only [rank_transpose] using zeroRows_rank hz
  · simpa only [rank_transpose] using proportionalRows_rank hp

end
end JSS.Multiplicity
