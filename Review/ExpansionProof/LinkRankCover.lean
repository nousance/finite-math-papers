module

public import Review.ExpansionProof.LinkRankDefs

/-! # Types, signed partitions and the part outside their union -/

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Module Finset Expansion
open scoped Classical Matrix

variable {m n d k l : ℕ} {A : Board m n}

/-- Rank is bounded by the number of distinct row types. -/
theorem rank_le_types (A : Board m n) : A.rank ≤ types A := by
  simpa only [Matrix.finrank_span_range_col, types] using
    Lift.dim_le_numClasses (Submodule.span ℝ (Set.range A.col))

theorem hits_iff_types (hd : d+k=m) (hr : A.rank = d) :
    hits (Partition.family m k) A ↔ types A = d := by
  let V := Submodule.span ℝ (Set.range A.col)
  constructor
  · rintro ⟨U, hu, hf⟩
    obtain ⟨e, C, he, rfl⟩ := Partition.mem_family.mp hu
    have hed : e = d := by omega
    subst e
    refine le_antisymm ?_ (hr.ge.trans (rank_le_types _))
    have sub : univ.image (Lift.classRep V) ⊆
        univ.image (fun j : Fin d => Lift.classRep V (C.rep j)) := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := mem_image.mp hi
      refine mem_image.mpr ⟨C.block j, mem_univ _, ((Lift.copy_iff_rep V _ _).mp ?_).symm⟩
      exact ⟨C.orient j, fun x hx => C.mem_iff.mp (fits_iff_le.mp hf hx) j⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · intro ht
    exact ⟨_, Partition.mem_family.mpr ⟨d, Lift.system (Lift.signing V ht), hd, rfl⟩,
      fits_iff_le.mpr (Lift.le_system V ht)⟩

def outside (m n d : ℕ) : ℕ :=
  count m n d fun A => d < types A ∧ d < types Aᵀ

theorem blocks_eq (hd : d+k=m) : (Partition.family m k).card = blocks m d := by
  rw [Partition.card_family, Partition.A, ite_eq_left (show k ≤ m by omega), blocks,
    show m-d=k by omega, show m-k=d by omega]

/-- Split the canonical part and its complement without truncated subtraction. -/
theorem with_outside (hd : d+k=m) (he : d+l=n) :
    count m n d (fun _ => True) + blocks m d * blocks n d * fullCount d d =
      blocks m d * fullCount d n + blocks n d * fullCount d m + outside m n d := by
  let P := fun A : Board m n => hits (Partition.family m k) A
  let Q := fun A : Board m n => hits (Partition.family n l) Aᵀ
  have h := count_or d P Q
  have hc : outside m n d + count m n d (fun A => P A ∨ Q A) =
      count m n d (fun _ => True) := by
    simp only [outside, count, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hr : (signMatrix x).rank = d
    · have hr' := (Matrix.rank_transpose (signMatrix x)).trans hr
      have ht := hr.ge.trans (rank_le_types (signMatrix x))
      have ht' := hr'.ge.trans (rank_le_types (signMatrix x)ᵀ)
      simp only [P, Q, hits_iff_types hd hr, hits_iff_types he hr', hr, true_and]
      split_ifs <;> omega
    · simp [hr]
  dsimp only [P, Q] at h
  rw [both_count hd he (Subset.refl _) (Subset.refl _), row_count hd (Subset.refl _),
    col_count he (Subset.refl _), blocks_eq hd, blocks_eq he] at h
  rw [← hc, add_assoc, h, add_comm]

end FiniteMath.Boundary.Links.Fiber
end
