module

public import Review.CliqueMoreProof.CliqueSets
public import Review.CliqueCountProof.CliquePadding
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The graph with six binary digits

A clique of `m` vertices and three more vertices `y = m`, `x = m+1` and `x' = m+2`. Here `y` sees the
first `a₂` core vertices, `x` the next `a₁`, and `x'` the first `a₄` and the first `a₃ - a₄` from `a₂` on.
Only `x` and `x'` are not adjacent. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueMore
open scoped Classical

/-- The smaller neighbours of a vertex. -/
def handRel (m a₁ a₂ a₃ a₄ i j : ℕ) : Prop := i < j ∧ (j < m ∨ (j = m ∧ i < a₂) ∨
  (j = m+1 ∧ (i = m ∨ (a₂ ≤ i ∧ i < a₂+a₁))) ∨
  (j = m+2 ∧ (i = m ∨ i < a₄ ∨ (a₂ ≤ i ∧ i < a₂+(a₃-a₄)))))

/-- The graph. -/
def handGraph (m a₁ a₂ a₃ a₄ : ℕ) : SimpleGraph ℕ where
  Adj i j := handRel m a₁ a₂ a₃ a₄ i j ∨ handRel m a₁ a₂ a₃ a₄ j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact absurd h.1 (lt_irrefl _)⟩

lemma spectrum_of (G : SimpleGraph ℕ) (n : ℕ) : cl G (range n) ∈ CliqueCounts.spectrum n := by
  let H : SimpleGraph (Fin n) := G.comap fun i => i.val
  have h : #(univ.filter fun S : Finset (Fin n) => H.IsClique (S : Set (Fin n))) = cl G (range n) :=
    card_cl G H fun _ _ => Iff.rfl
  rw [← h]
  refine CliqueCounts.mem_spectrum.mpr ⟨H, ?_⟩
  unfold CliqueCounts.cliques
  congr

section
variable {m a₁ a₂ a₃ a₄ i j : ℕ}

lemma hand_core (hi : i < m) (hj : j < m) (h : i ≠ j) : (handGraph m a₁ a₂ a₃ a₄).Adj i j := by
  rcases lt_or_gt_of_ne h with h | h
  · exact .inl ⟨h, .inl hj⟩
  · exact .inr ⟨h, .inl hi⟩

lemma hand_y (hi : i < m) : (handGraph m a₁ a₂ a₃ a₄).Adj m i ↔ i < a₂ := by
  change handRel m a₁ a₂ a₃ a₄ m i ∨ handRel m a₁ a₂ a₃ a₄ i m ↔ _
  unfold handRel
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h | h | h⟩) <;> omega
  · exact fun h => .inr ⟨hi, .inr (.inl ⟨rfl, h⟩)⟩

lemma hand_x (hi : i < m) : (handGraph m a₁ a₂ a₃ a₄).Adj (m+1) i ↔ a₂ ≤ i ∧ i < a₂+a₁ := by
  change handRel m a₁ a₂ a₃ a₄ (m+1) i ∨ handRel m a₁ a₂ a₃ a₄ i (m+1) ↔ _
  unfold handRel
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h | ⟨-, h | h⟩ | h⟩) <;> omega
  · exact fun h => .inr ⟨by omega, .inr (.inr (.inl ⟨rfl, .inr h⟩))⟩

lemma hand_xy : (handGraph m a₁ a₂ a₃ a₄).Adj (m+1) m :=
  .inr ⟨by omega, .inr (.inr (.inl ⟨rfl, .inl rfl⟩))⟩

lemma hand_x' (hi : i < m) : (handGraph m a₁ a₂ a₃ a₄).Adj (m+1+1) i ↔ i < a₄ ∨ (a₂ ≤ i ∧ i < a₂+(a₃-a₄)) := by
  change handRel m a₁ a₂ a₃ a₄ (m+2) i ∨ handRel m a₁ a₂ a₃ a₄ i (m+2) ↔ _
  unfold handRel
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h | h | ⟨-, h | h⟩⟩) <;> omega
  · exact fun h => .inr ⟨by omega, .inr (.inr (.inr ⟨rfl, .inr h⟩))⟩

lemma hand_x'y : (handGraph m a₁ a₂ a₃ a₄).Adj (m+1+1) m :=
  .inr ⟨by omega, .inr (.inr (.inr ⟨rfl, .inl rfl⟩))⟩

lemma hand_x'x (h : a₂ + a₃ ≤ m) (h' : a₄ ≤ m) : ¬(handGraph m a₁ a₂ a₃ a₄).Adj (m+1+1) (m+1) := by
  change ¬(handRel m a₁ a₂ a₃ a₄ (m+2) (m+1) ∨ handRel m a₁ a₂ a₃ a₄ (m+1) (m+2))
  unfold handRel
  rintro (⟨h, -⟩ | ⟨-, h | h | h | ⟨-, h | h⟩⟩) <;> omega

end

theorem hand_graph {m a₁ a₂ a₃ a₄ : ℕ} (h₃₄ : a₄ < a₃) (h₂₃ : a₃ < a₂) (h₁₂ : a₂ < a₁) (half : 2*a₁ < m) :
    2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1 ∈ CliqueCounts.spectrum (m+3) := by
  generalize hG : handGraph m a₁ a₂ a₃ a₄ = G
  have core {U : Finset ℕ} (h : U ⊆ range m) : G.IsClique (U : Set ℕ) := by
    intro i hi j hj hij
    rw [← hG]
    exact hand_core (mem_range.mp (h hi)) (mem_range.mp (h hj)) hij
  have c0 : cl G (range m) = 2^m := by rw [cl_complete (core subset_rfl), card_range]
  -- the vertex `y`
  have f1 : (range m).filter (G.Adj m) = range a₂ := by
    ext i
    rw [mem_filter, mem_range, mem_range, ← hG]
    constructor
    · exact fun h => (hand_y h.1).mp h.2
    · intro h
      have h' : i < m := by omega
      exact ⟨h', (hand_y h').mpr h⟩
  have c1 : cl G (range (m+1)) = 2^m + 2^a₂ := by
    rw [range_add_one, cl_attach (by simp) f1 (core (range_subset_range.mpr (by omega))), c0, card_range]
  -- the vertex `x`
  have f2 : (range (m+1)).filter (G.Adj (m+1)) = insert m (Ico a₂ (a₂+a₁)) := by
    ext i
    rw [mem_filter, mem_range, mem_insert, mem_Ico, ← hG]
    constructor
    · rintro ⟨h, h'⟩
      rcases (show i = m ∨ i < m by omega) with rfl | hi
      · exact .inl rfl
      · exact .inr ((hand_x hi).mp h')
    · rintro (rfl | h)
      · exact ⟨by omega, hand_xy⟩
      · exact ⟨by omega, (hand_x (by omega)).mpr h⟩
  have f2' : (Ico a₂ (a₂+a₁)).filter (G.Adj m) = ∅ := by
    refine filter_eq_empty_iff.mpr fun i hi h => ?_
    have := mem_Ico.mp hi
    rw [← hG, hand_y (by omega)] at h
    omega
  have s2 : Ico a₂ (a₂+a₁) ⊆ range m := fun i hi => mem_range.mpr (by have := mem_Ico.mp hi; omega)
  have c2 : cl G (range (m+1+1)) = 2^m + 2^a₂ + (2^a₁ + 1) := by
    rw [range_add_one, cl_insert (by simp), c1, f2, cl_insert (by simp; omega), f2', cl_empty,
      cl_complete (core s2), Nat.card_Ico, Nat.add_sub_cancel_left]
  -- the vertex `x'`
  have f3 : (range (m+1+1)).filter (G.Adj (m+1+1)) = insert m (range a₄ ∪ Ico a₂ (a₂+(a₃-a₄))) := by
    ext i
    rw [mem_filter, mem_range, mem_insert, mem_union, mem_range, mem_Ico, ← hG]
    constructor
    · rintro ⟨h, h'⟩
      rcases (show i = m+1 ∨ i = m ∨ i < m by omega) with rfl | rfl | hi
      · exact absurd h' (hand_x'x (by omega) (by omega))
      · exact .inl rfl
      · exact .inr ((hand_x' hi).mp h')
    · rintro (rfl | h)
      · exact ⟨by omega, hand_x'y⟩
      · exact ⟨by omega, (hand_x' (by omega)).mpr h⟩
  have f3' : (range a₄ ∪ Ico a₂ (a₂+(a₃-a₄))).filter (G.Adj m) = range a₄ := by
    ext i
    rw [mem_filter, mem_union, mem_range, mem_Ico, ← hG]
    constructor
    · rintro ⟨h, h'⟩
      rw [hand_y (by omega)] at h'
      omega
    · intro h
      exact ⟨.inl h, (hand_y (by omega)).mpr (by omega)⟩
  have s3 : range a₄ ∪ Ico a₂ (a₂+(a₃-a₄)) ⊆ range m := by
    intro i hi
    rw [mem_union, mem_range, mem_Ico] at hi
    exact mem_range.mpr (by omega)
  have n3 : #(range a₄ ∪ Ico a₂ (a₂+(a₃-a₄))) = a₃ := by
    rw [card_union_of_disjoint, card_range, Nat.card_Ico]
    · omega
    · exact disjoint_left.mpr fun i h1 h2 => by
        have := mem_range.mp h1
        have := mem_Ico.mp h2
        omega
  have c3 : cl G (range (m+1+1+1)) = 2^m + 2^a₂ + (2^a₁ + 1) + (2^a₃ + 2^a₄) := by
    rw [range_add_one, cl_insert (by simp), c2, f3, cl_insert (by simp; omega), f3',
      cl_complete (core s3), n3, cl_complete (core (range_subset_range.mpr (by omega))), card_range]
  have h := spectrum_of G (m+3)
  rw [show m+3 = m+1+1+1 by rfl, c3] at h
  rwa [show 2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1 = 2^m + 2^a₂ + (2^a₁ + 1) + (2^a₃ + 2^a₄) by ring]

end CliqueTopology
