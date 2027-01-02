module

public import Review.ExpansionProof.LinkFiberCopy

@[expose] public section

/-! # Disjoint families at exact rank -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Module Expansion
open scoped Classical Matrix

variable {m n d k : ℕ} {V W : Core.Space m} {F : Finset (Core.Space m)} {A : Board m n}

/-- At exact rank the column span fills every admissible space containing it. -/
theorem fits_iff_eq (hd : d+k=m) (hv : V ∈ Partition.family m k) (hr : A.rank = d) :
    fits V A ↔ Submodule.span ℝ (Set.range A.col) = V := by
  rw [fits_iff_le]
  refine ⟨fun h => Submodule.eq_of_le_of_finrank_le h ?_, fun he => he.le⟩
  rw [Matrix.finrank_span_range_col, hr]
  exact (Nat.add_right_cancel ((Partition.family_iff.mp hv).1.trans hd.symm)).le

/-- Two fitting labelled systems of the prescribed defect coincide. -/
theorem fits_unique (hd : d+k=m) (hv : V ∈ Partition.family m k)
    (hw : W ∈ Partition.family m k) (hr : A.rank = d) (hV : fits V A) (hW : fits W A) :
    V = W :=
  ((fits_iff_eq hd hv hr).mp hV).symm.trans ((fits_iff_eq hd hw hr).mp hW)

theorem hits_iff_mem (hd : d+k=m) (hf : F ⊆ Partition.family m k) (hr : A.rank = d) :
    hits F A ↔ Submodule.span ℝ (Set.range A.col) ∈ F := by
  constructor
  · rintro ⟨V, hv, hV⟩
    rwa [(fits_iff_eq hd (hf hv) hr).mp hV]
  · intro h
    exact ⟨_, h, (fits_iff_eq hd (hf h) hr).mpr rfl⟩

/-- Partition the exact-rank event according to the unique column span.
The second condition may depend on every entry of the matrix. -/
theorem count_hits_sum (hd : d+k=m) (hf : F ⊆ Partition.family m k)
    (E : Board m n → Prop) :
    count m n d (fun A => hits F A ∧ E A) =
      ∑ V ∈ F, count m n d (fun A => fits V A ∧ E A) := by
  simp only [count, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (signMatrix x).rank = d ∧ hits F (signMatrix x) ∧ E (signMatrix x)
  · rw [ite_eq_left h]
    obtain ⟨hr, ⟨V, hv, hV⟩, he⟩ := h
    rw [sum_eq_single_of_mem V hv, ite_eq_left ⟨hr, hV, he⟩]
    intro W hw hne
    exact ite_eq_right fun h' => hne (fits_unique hd (hf hw) (hf hv) hr h'.2.1 hV)
  · rw [ite_eq_right h]
    symm
    exact sum_eq_zero fun V hv => ite_eq_right fun h' => h ⟨h'.1, ⟨V, hv, h'.2.1⟩, h'.2.2⟩

/-- Transposing a Boolean array preserves exact rank and swaps the dimensions. -/
theorem count_transpose (d : ℕ) (E : Board n m → Prop) :
    count m n d (fun A => E Aᵀ) = count n m d E := by
  let e : SignArray m n ≃ SignArray n m :=
    ⟨fun x i j => x j i, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  unfold count
  refine card_equiv e fun x => ?_
  rw [mem_filter, mem_filter, show signMatrix (e x) = (signMatrix x)ᵀ from rfl,
    Matrix.rank_transpose]
  simp only [mem_univ]

end FiniteMath.Boundary.Links.Fiber
end
