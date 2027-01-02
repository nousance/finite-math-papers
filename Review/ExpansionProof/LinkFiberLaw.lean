module

public import Review.ExpansionProof.LinkFiberCount
public import Review.ExpansionProof.LinkFiberSum

@[expose] public section

/-! # An exact finite count with the side of the relation recorded

The two input selections are independent. On a square, keep even an
identical signed partition on the two sides as two different witnesses.
On a proper rectangle only the row side belongs to the leading list.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Expansion Finset
open scoped Classical Matrix

variable {m n d k : ℕ} {F : Finset (Core.Space m)} {G : Finset (Core.Space n)}

/-- The number of completions per witness after ruling out the other side. -/
def perWitness (m n d k : ℕ) : ℕ :=
  fullCount d n - (columns m n k).card * fullCount d d

theorem count_union (hd : d+k=m) (hf : F ⊆ Partition.family m k)
    (hg : G ⊆ columns m n k) :
    count m n d (fun A => hits F A ∨ hits G Aᵀ) + F.card * G.card * fullCount d d =
      (F.card + G.card) * fullCount d n := by
  by_cases h : m = n
  · subst n
    rw [columns,ite_eq_left rfl] at hg
    rw [← both_count hd hd hf hg, count_or d (hits F) (fun A => hits G Aᵀ),
      row_count hd hf, col_count hd hg, add_mul]
  · have hG : G = ∅ := by simpa [columns,h] using hg
    have hE : (fun A : Board m n => hits F A ∨ hits G Aᵀ) = hits F := by
      funext A
      simp [hG,hits]
    rw [hE,row_count hd hf,hG]
    simp

theorem count_single (hd : d+k=m) (hf : F ⊆ Partition.family m k)
    (hg : G ⊆ columns m n k) :
    count m n d (uniqueHit k F G) = (F.card + G.card) * perWitness m n d k := by
  by_cases h : m = n
  · subst n
    rw [columns,ite_eq_left rfl] at hg
    rw [count_one_split d hf, columns, ite_eq_left rfl, row_count hd hf, col_count hd hg,
      both_count hd hd hf (Subset.refl _), both_count hd hd (Subset.refl _) hg,
      perWitness, columns, ite_eq_left rfl, add_mul, Nat.mul_sub,Nat.mul_sub,
      ← mul_assoc,← mul_assoc,mul_comm G.card (Partition.family m k).card]
  · have hG : G = ∅ := by simpa [columns,h] using hg
    have hE : uniqueHit k F G = hits F := by
      funext A
      simp [uniqueHit,columns,hG,h,hits]
    rw [hE,row_count hd hf,hG]
    simp [perWitness,columns,h]

theorem unique_iff (hd : d+k=m) (hf : F ⊆ Partition.family m k)
    (hg : G ⊆ columns m n k) {A : Board m n} (hr : A.rank = d) :
    uniqueHit k F G A ↔
    ((∃! V, V ∈ Partition.family m k ∧ fits V A) ∧ hits F A ∧ ¬ hits (columns m n k) Aᵀ) ∨
    ((∃! W, W ∈ columns m n k ∧ fits W Aᵀ) ∧ hits G Aᵀ ∧ ¬ hits (Partition.family m k) A) := by
  constructor
  · rintro (h|h)
    · obtain ⟨V,hV,hv⟩ := h.1
      exact Or.inl ⟨⟨V,⟨hf hV,hv⟩,fun _ hW =>
        fits_unique hd hW.1 (hf hV) hr hW.2 hv⟩,h⟩
    · obtain ⟨V,hV,hv⟩ := h.1
      have hv' := hg hV
      by_cases he : m=n
      · subst n
        rw [columns,ite_eq_left rfl] at hv' ⊢
        exact Or.inr ⟨⟨V,⟨hv',hv⟩,fun _ hW =>
          fits_unique hd hW.1 hv' (by rw [Matrix.rank_transpose,hr]) hW.2 hv⟩,h⟩
      · simp [columns,he] at hv'
  · exact fun h => h.imp And.right And.right

end FiniteMath.Boundary.Links.Fiber
end
