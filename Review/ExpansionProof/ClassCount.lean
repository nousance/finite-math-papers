module

public import Review.ExpansionProof.ClassFiber
public import Review.ExpansionProof.TableDefs

@[expose] public section

/-!
# Counting ordered presentations

Choose the first block from all labels and the second from the
complement. The remaining labels constitute the third block.
-/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset
open scoped Classical

variable {s : ℕ}

private def colors (s i j : ℕ) : Finset (Fin s → Fin 3) :=
  univ.filter fun f => (block f 0).card = i ∧ (block f 1).card = j

private theorem mem_colors {f : Fin s → Fin 3} {i j : ℕ} :
    f ∈ colors s i j ↔ (block f 0).card = i ∧ (block f 1).card = j := by
  simp [colors]

private def paint (A B : Finset (Fin s)) (x : Fin s) : Fin 3 :=
  if x ∈ A then 0 else if x ∈ B then 1 else 2

private theorem paint_zero (A B : Finset (Fin s)) : block (paint A B) 0 = A := by
  ext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [paint,ha,hb]

private theorem paint_one {A B : Finset (Fin s)} (hB : B ⊆ Aᶜ) :
    block (paint A B) 1 = B := by
  ext x
  by_cases hb : x ∈ B
  · simp [paint,hb,mem_compl.mp (hB hb)]
  · by_cases ha : x ∈ A <;> simp [paint,hb,ha]

private theorem paint_blocks (f : Fin s → Fin 3) :
    paint (block f 0) (block f 1) = f := by
  funext x
  simp only [paint,mem_block]
  generalize f x = j
  fin_cases j <;> rfl

private theorem card_at_block (A : Finset (Fin s)) {i : ℕ} (hA : A.card = i) (j : ℕ) :
    ((colors s i j).filter fun f => block f 0 = A).card = (s - i).choose j := by
  have he : (s - i).choose j = (powersetCard j Aᶜ).card := by
    rw [card_powersetCard,card_compl,Fintype.card_fin,hA]
  rw [he]
  apply card_bij' (fun f _ => block f 1) (fun B _ => paint A B)
  · intro f hf
    obtain ⟨hf',rfl⟩ := mem_filter.mp hf
    refine mem_powersetCard.mpr ⟨?_,(mem_colors.mp hf').2⟩
    intro x hx
    simp [mem_block.mp hx]
  · intro B hB
    obtain ⟨hb,hj⟩ := mem_powersetCard.mp hB
    rw [mem_filter,mem_colors,paint_zero,paint_one hb]
    exact ⟨⟨hA,hj⟩,rfl⟩
  · intro f hf
    rw [← (mem_filter.mp hf).2,paint_blocks]
  · intro B hB
    exact paint_one (mem_powersetCard.mp hB).1

private theorem card_colors (s i j : ℕ) :
    (colors s i j).card = s.choose i * (s-i).choose j := by
  have h : Set.MapsTo (fun f : Fin s → Fin 3 => block f 0) (↑(colors s i j))
      (↑(powersetCard i (univ : Finset (Fin s)))) := by
    intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_colors.mp hf).1⟩
  rw [card_eq_sum_card_fiberwise h]
  rw [sum_congr rfl (fun A hA => card_at_block A (mem_powersetCard.mp hA).2 j),
    sum_const,card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul]

def shape (p : Code s) : ℕ × ℕ × ℕ :=
  ((block p.1 0).card,(block p.1 1).card,(block p.1 2).card)

theorem shape_sum (p : Code s) : (shape p).1 + (shape p).2.1 + (shape p).2.2 = s :=
  sum_card_block p.1

def multiplicity (i j k : ℕ) : ℕ :=
  (i+j+k).choose i * (j+k).choose j * 2^(i+j+k)

theorem card_shape {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : s = i+j+k) :
    ((codes s).filter fun p => shape p = (i,j,k)).card = multiplicity i j k := by
  have he : ((codes s).filter fun p => shape p = (i,j,k)) =
      colors s i j ×ˢ (univ : Finset (Fin s → Bool)) := by
    ext ⟨f,b⟩
    simp only [mem_filter,mem_codes,shape,Prod.mk.injEq,mem_product,mem_colors,mem_univ,and_true]
    constructor
    · exact fun h => ⟨h.2.1,h.2.2.1⟩
    · rintro ⟨h₀,h₁⟩
      have h := sum_card_block f
      exact ⟨⟨card_pos.mp (h₀.symm ▸ hi),card_pos.mp (h₁.symm ▸ hj)⟩,h₀,h₁,by omega⟩
  rw [he,card_product,card_colors,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,hk,show i+j+k-i = j+k by omega]
  rfl

end FiniteMath.Boundary.Classes
end
