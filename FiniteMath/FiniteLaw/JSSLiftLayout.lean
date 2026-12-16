module

public import FiniteMath.FiniteLaw.JSSLiftGraph
public import FiniteMath.FiniteLaw.JSSLiftSupport
public import FiniteMath.FiniteLaw.JSSLiftCover

@[expose] public section

/-!
# A full lifted graph with a quiet middle block

The family of layouts depends on the dimensions and the hit budget.
The graph and the member of this family are allowed to depend on the matrix.
Only the right-kernel condition is used here. The other condition is
available for counting the exceptional rows.
-/

noncomputable section
namespace JSS
open Finset Matrix
open scoped Classical

variable {q m n r J L a b H W : ℕ} [Fact q.Prime]

theorem exists_dense_layouts {ι : Type} [Fintype ι]
    (w : ι → ℝ) (A : ι → ℤ_[q]) (ρ : ℝ)
    (hL : 0 < L) (hLJ : L ≤ J) (hs : n = r + a + b + b)
    (hw : r + H ≤ W) (hb : H * q ^ (L*r) ≤ b)
    (hquiet : ∀ V : Fin b → G q L r,
      (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H ≤ #{j | χ (V j) ≠ 1}) → Quiet w A ρ V) :
    ∃ S : Finset (LiftOrder n r a b), S.card ≤ (n+1)^(r+H*q^(L*r)) ∧
      ∀ X : Matrix (Fin m) (Fin n) ℤ_[q], DenseResidual W r X →
        ∃ E ∈ S, ∃ V : Fin n → G q J r,
          (∀ i, V (E.symm (.inl i)) = Pi.single i 1) ∧
          (∀ i, ∑ j, (PadicInt.toZModPow J (X i j)).val • V j = 0) ∧
          Quiet w A ρ (fun t => reduce hLJ (V (E.symm (.inr (.inr (.inl t)))))) := by
  obtain ⟨S, hS, hcover⟩ := lift_order_cover hs hb
  refine ⟨S, hS, ?_⟩
  intro X hx
  obtain ⟨I, V, hI, hV⟩ := padic_full_lift X (hx.1.trans (min_le_right _ _)) J
  let hits (χ : AddChar (G q L r) ℂ) (j : Fin n) := χ (reduce hLJ (V j)) ≠ 1
  obtain ⟨T, hT, ht, hhit⟩ := lift_hit_set I hits hw
    (nonzero_character_columns X hx.2.1 I V hI hV hL hLJ)
  rw [AddChar.card_eq, card_G] at ht
  obtain ⟨E, he, hp, hm⟩ := hcover I T hT ht
  refine ⟨E, he, V, fun i => by rw [hp, hI], hV, hquiet _ ?_⟩
  intro χ hχ
  let pos (t : Fin b) := E.symm (.inr (.inr (.inl t)))
  apply (hhit χ hχ).trans
  apply le_trans _ (card_image_le (f := pos))
  apply card_le_card
  intro j hj
  obtain ⟨hjT, hh⟩ := mem_filter.mp hj
  obtain ⟨t, ht⟩ := hm j hjT
  exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht.symm ▸ hh⟩, ht⟩

/-- Block form used in row-probability estimates. Pivots are inserted by
liftAssemble and do not contribute to the number of free graph entries. -/
theorem exists_dense_layout_blocks {ι : Type} [Fintype ι]
    (w : ι → ℝ) (A : ι → ℤ_[q]) (ρ : ℝ)
    (hL : 0 < L) (hLJ : L ≤ J) (hs : n = r + a + b + b)
    (hw : r + H ≤ W) (hb : H * q ^ (L*r) ≤ b)
    (hquiet : ∀ V : Fin b → G q L r,
      (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H ≤ #{j | χ (V j) ≠ 1}) → Quiet w A ρ V) :
    ∃ S : Finset (LiftOrder n r a b), S.card ≤ (n+1)^(r+H*q^(L*r)) ∧
      ∀ X : Matrix (Fin m) (Fin n) ℤ_[q], DenseResidual W r X →
        ∃ E ∈ S, ∃ V : Smooth.Blocks (G q J r) a b,
          (∀ i, ∑ j, (PadicInt.toZModPow J (X i j)).val • liftAssemble E V j = 0) ∧
          Quiet w A ρ (fun t => reduce hLJ (V.2.1 t)) := by
  obtain ⟨S, hS, h⟩ := exists_dense_layouts (m := m) w A ρ hL hLJ hs hw hb hquiet
  refine ⟨S, hS, ?_⟩
  intro X hX
  obtain ⟨E, he, V, hp, hV, hlow⟩ := h X hX
  refine ⟨E, he, liftBlocks E V, ?_, hlow⟩
  rw [liftAssemble_liftBlocks E V hp]
  exact hV

end JSS
