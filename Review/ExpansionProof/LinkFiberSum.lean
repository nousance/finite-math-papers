module

public import Review.ExpansionProof.LinkFiberSumSplit

@[expose] public section

/-! # Finite counts for prescribed signed partitions at exact rank -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Module Expansion
open scoped Classical Matrix

variable {m n d k l : ℕ}

/-- Keep an arbitrary condition on which spaces contain all rows.
Removing the signed copies leaves the condition unchanged. -/
theorem count_hits_fits (hd : d+k=m) {F : Finset (Core.Space m)}
    (hf : F ⊆ Partition.family m k) (E : (Core.Space n → Prop) → Prop) :
    count m n d (fun A => hits F A ∧ E (fun U => fits U Aᵀ)) =
      F.card * count d n d (fun A => E (fun U => fits U Aᵀ)) := by
  rw [count_hits_sum hd hf]
  rw [sum_congr rfl (fun V hv => strip_fits d (hf hv) hd E), sum_const, smul_eq_mul]

/-- Each selected row partition gives one copy of the full-row-rank arrays. -/
theorem row_count (hd : d+k=m) {F : Finset (Core.Space m)}
    (hf : F ⊆ Partition.family m k) :
    count m n d (hits F) = F.card * fullCount d n := by
  simpa only [count, fullCount, and_true] using
    count_hits_fits (n := n) hd hf (fun _ => True)

/-- Column partitions give the corresponding count with the dimensions swapped. -/
theorem col_count (he : d+l=n) {G : Finset (Core.Space n)}
    (hg : G ⊆ Partition.family n l) :
    count m n d (fun A => hits G Aᵀ) = G.card * fullCount d m := by
  rw [count_transpose d (hits G), row_count he hg]

/-- After removal on both sides, each pair of prescribed systems leaves
a square sign array of full rank. -/
theorem both_count (hd : d+k=m) (he : d+l=n) {F : Finset (Core.Space m)}
    {G : Finset (Core.Space n)} (hf : F ⊆ Partition.family m k)
    (hg : G ⊆ Partition.family n l) :
    count m n d (fun A => hits F A ∧ hits G Aᵀ) = F.card * G.card * fullCount d d := by
  have h : count m n d (fun A => hits F A ∧ hits G Aᵀ) =
      F.card * count d n d (fun A => hits G Aᵀ) :=
    count_hits_fits hd hf (fun Q => ∃ W ∈ G, Q W)
  rw [h, col_count he hg, Nat.mul_assoc]

end FiniteMath.Boundary.Links.Fiber
end
