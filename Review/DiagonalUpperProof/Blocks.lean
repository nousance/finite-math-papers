module

public import Review.DiagonalUpperProof.Upper
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # Equality means disjoint complete blocks -/

set_option autoImplicit false

noncomputable section
namespace DiagonalUpper
open Finset
open scoped Nat Classical

variable {α β : Type} [Fintype α] [Fintype β] {d e : ℕ}

/-- The rows and columns fall into q classes of e rows and d columns, and G joins equal classes. -/
def Blocks (d e : ℕ) (G : α → β → Prop) : Prop :=
  ∃ (q : ℕ) (ρ : α → Fin q) (κ : β → Fin q),
    (∀ b, #{i | ρ i = b} = e) ∧ (∀ b, #{j | κ j = b} = d) ∧ ∀ i j, G i j ↔ ρ i = κ j

variable {G : α → β → Prop}

theorem blocks_of_same (h : Bireg d e G) (hd : 1 ≤ d) (he : 1 ≤ e)
    (same : ∀ (i j : α) (x : β), G i x → G j x → ∀ y, G i y → G j y) : Blocks d e G := by
  let N : α → Finset β := fun i => {y | G i y}
  have eqN : ∀ i j x, G i x → G j x → N i = N j := by
    intro i j x hi hj
    ext y
    simp only [N, mem_filter, mem_univ, true_and]
    exact ⟨same i j x hi hj y, same j i x hj hi y⟩
  have pick : ∀ y : β, ∃ i, G i y := by
    intro y
    have : 0 < #{i | G i y} := by rw [h.col y]; exact he
    obtain ⟨i, hi⟩ := card_pos.1 this
    exact ⟨i, (mem_filter.1 hi).2⟩
  choose p hp using pick
  let S : Finset (Finset β) := univ.image N
  let E : S ≃ Fin #S := S.equivFin
  refine ⟨#S, fun i => E ⟨N i, mem_image_of_mem _ (mem_univ i)⟩, fun y => E ⟨N (p y), mem_image_of_mem _ (mem_univ _)⟩, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨⟨s, hs⟩, rfl⟩ := E.surjective b
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs
    have : 0 < #{y | G i y} := by rw [h.row i]; exact hd
    obtain ⟨y, hy⟩ := card_pos.1 this
    have hy := (mem_filter.1 hy).2
    rw [← h.col y]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    refine ⟨fun c => ?_, fun c => eqN j i y c hy⟩
    have : y ∈ N j := by rw [c]; exact mem_filter.2 ⟨mem_univ _, hy⟩
    exact (mem_filter.1 this).2
  · intro b
    obtain ⟨⟨s, hs⟩, rfl⟩ := E.surjective b
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs
    rw [← h.row i]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    refine ⟨fun c => ?_, fun c => eqN _ _ y (hp y) c⟩
    have : y ∈ N i := by rw [← c]; exact mem_filter.2 ⟨mem_univ _, hp y⟩
    exact (mem_filter.1 this).2
  · intro i y
    simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    refine ⟨fun c => eqN _ _ y c (hp y), fun c => ?_⟩
    have : y ∈ N i := by rw [c]; exact mem_filter.2 ⟨mem_univ _, hp y⟩
    exact (mem_filter.1 this).2

/-- A matching is a choice of an injection in every block. -/
def split {q : ℕ} (ρ : α → Fin q) (κ : β → Fin q) (hG : ∀ i j, G i j ↔ ρ i = κ j) :
    {f // f ∈ full G} ≃ ∀ b : Fin q, ({i // ρ i = b} ↪ {j // κ j = b}) where
  toFun f b := ⟨fun i => ⟨f.1 i.1, ((hG _ _).1 ((mem_filter.1 f.2).2.2 i.1)).symm.trans i.2⟩, by
    intro i i' h
    exact Subtype.ext ((mem_filter.1 f.2).2.1 (congrArg Subtype.val h))⟩
  invFun g := ⟨fun i => (g (ρ i) ⟨i, rfl⟩).1, by
    have move : ∀ b (i : α) (h : ρ i = b), (g (ρ i) ⟨i, rfl⟩).1 = (g b ⟨i, h⟩).1 := by
      intro b i h; subst h; rfl
    refine mem_filter.2 ⟨mem_univ _, fun i i' h => ?_, fun i => (hG _ _).2 (g (ρ i) ⟨i, rfl⟩).2.symm⟩
    have r : ρ i' = ρ i := by
      rw [← (g (ρ i) ⟨i, rfl⟩).2, ← (g (ρ i') ⟨i', rfl⟩).2]; exact congrArg κ h.symm
    simp only at h
    rw [move (ρ i) i' r] at h
    exact congrArg Subtype.val ((g (ρ i)).injective (Subtype.ext h))⟩
  left_inv f := rfl
  right_inv g := by
    funext b
    ext ⟨i, hi⟩
    subst hi; rfl

omit [Fintype α] in
lemma blocks_width {q : ℕ} {κ : β → Fin q} (hκ : ∀ b, #{j | κ j = b} = d) :
    Fintype.card β = q * d := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset β)) (t := (univ : Finset (Fin q))) (f := κ) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [sum_congr rfl fun b _ => hκ b] at this
  simpa using this

theorem eq_of_blocks (hd : 1 ≤ d) (h : Blocks d e G) :
    (#(full G) : ℝ) = (d.descFactorial e : ℝ) ^ ((Fintype.card β : ℝ) / d) := by
  obtain ⟨q, ρ, κ, h1, h2, h3⟩ := h
  have c : #(full G) = d.descFactorial e ^ q := by
    rw [← Fintype.card_coe, Fintype.card_congr (split ρ κ h3), Fintype.card_pi]
    rw [prod_congr rfl fun b _ => by
      rw [Fintype.card_embedding_eq, Fintype.card_subtype, Fintype.card_subtype, h1 b, h2 b]]
    simp
  have d0 : (d : ℝ) ≠ 0 := by positivity
  rw [c, blocks_width h2]
  push_cast
  rw [mul_div_assoc, div_self d0, mul_one, Real.rpow_natCast]

theorem equality (h : Bireg d e G) (hd : 1 ≤ d) (he : 1 ≤ e) (ed : e ≤ d) :
    (#(full G) : ℝ) = (d.descFactorial e : ℝ) ^ ((Fintype.card β : ℝ) / d) ↔ Blocks d e G := by
  refine ⟨fun q => ?_, eq_of_blocks hd⟩
  obtain ⟨ne, t⟩ := tight_of_eq h hd he ed q
  exact blocks_of_same h hd he fun i j x hi hj y hy => same_row h ne t hi hj hy

end DiagonalUpper
