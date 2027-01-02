module

public import Review.ExpansionProof.LinkRankCompressSpan
public import Review.ExpansionProof.LiftCount

@[expose] public section

/-!
# Exact multiplicities of row and column types

Each positive-rank array is uniquely obtained by specifying a reduced
array, a signed partition of the row labels and a signed partition of
the column labels. The reduced labels are ordered by their least original
representatives, so no factorial corrections arise.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Expansion Compression
open scoped Classical Matrix

/-- Strip all repeated rows, retaining the exact column type count. -/
theorem compress_rows (m n d a b : ℕ) (hd : 0 < d) :
    sector m n d a b = blocks m a * sector a n d a b := by
  symm
  unfold sector count blocks
  rw [← Lift.card_signing, ← card_univ, ← card_product]
  refine card_bij (fun z _ => Copy.expand (Lift.system z.1) z.2) ?_ ?_ ?_
  · rintro ⟨q, x⟩ hx
    simp only [mem_product, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨hr, ht, ho⟩ := hx
    obtain ⟨he, _⟩ := decode q hd hr ht
    exact ⟨(Copy.rank _ _).trans hr, he, (opposite _ _).trans ho⟩
  · rintro ⟨q, x⟩ hx ⟨p, y⟩ hy he
    simp only [mem_product, mem_filter, mem_univ, true_and] at hx hy
    change Copy.expand (Lift.system q) x = Copy.expand (Lift.system p) y at he
    have hq := decode q hd hx.1 hx.2.1
    rw [he] at hq
    obtain ⟨_, h₁⟩ := hq
    obtain ⟨_, h₂⟩ := decode p hd hy.1 hy.2.1
    have h : q = p := h₁.symm.trans h₂
    subst p
    refine Prod.ext rfl ?_
    simpa only [Copy.reps_expand] using congrArg (Copy.reps (Lift.system q)) he
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨hr, ht, ho⟩ := hy
    obtain ⟨q, x, hx, he⟩ := encode y ht
    refine ⟨⟨q, x⟩, ?_, he⟩
    simp only [mem_product, mem_filter, mem_univ, true_and]
    rw [← Copy.rank (Lift.system q), ← opposite (Lift.system q), he]
    exact ⟨hr, hx, ho⟩

/-- Independent signed partitions of the two label sets multiply the
count of fully reduced arrays. Impossible dimensions give zero counts. -/
theorem compress (m n d a b : ℕ) (hd : 0 < d) :
    sector m n d a b = blocks m a * blocks n b * sector a b d a b := by
  rw [compress_rows m n d a b hd, sector_transpose a n d a b,
    compress_rows n a d b a hd, sector_transpose b a d b a, Nat.mul_assoc]

end FiniteMath.Boundary.Links.Fiber
end
