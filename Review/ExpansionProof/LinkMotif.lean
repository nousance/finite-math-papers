module

public import Review.ExpansionProof.LinkMotifRows
public import Review.ExpansionProof.LinkSplitPlace

@[expose] public section

/-!
# Signed triples and pairs on either side of a square sample

These are equivalences of events on individual matrices. A zero row
can agree with another zero row under either orientation.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Core Expansion
open scoped Classical Matrix

variable {m n : ℕ}

private theorem seen_rows_or_columns (F : Finset (Space n)) (x : Sample n n) :
    seen F x ↔
      (∃ V ∈ F, ∀ l, (fun i => realMat x i l) ∈ V) ∨
      (∃ V ∈ F, ∀ l, (fun i => (realMat x)ᵀ i l) ∈ V) := by
  constructor
  · rintro ⟨V,hV,h|h⟩
    · exact Or.inl ⟨V,hV,h⟩
    · exact Or.inr ⟨V,hV,h⟩
  · rintro (⟨V,hV,h⟩|⟨V,hV,h⟩)
    · exact ⟨V,hV,Or.inl h⟩
    · exact ⟨V,hV,Or.inr h⟩

/-- Three active labels give a signed triple of rows or of columns. -/
theorem seen_three_iff (x : Sample n n) :
    seen ((Partition.family n 2).filter (fun V => (active V).card = 3)) x ↔
      triple (realMat x) ∨ triple ((realMat x)ᵀ) := by
  rw [seen_rows_or_columns,triple_rows_iff,triple_rows_iff]

/-- Four active labels give two disjoint pairs of rows or two disjoint
pairs of columns, with independently chosen orientations. -/
theorem seen_four_iff (x : Sample n n) :
    seen ((Partition.family n 2).filter (fun V => (active V).card = 4)) x ↔
      pairs (realMat x) ∨ pairs ((realMat x)ᵀ) := by
  rw [seen_rows_or_columns,pairs_rows_iff,pairs_rows_iff]

/-- The two support cases exhaust the entire signed family at defect two.
The events can overlap. -/
theorem seen_two_iff (x : Sample n n) :
    seen (Partition.family n 2) x ↔
      (triple (realMat x) ∨ triple ((realMat x)ᵀ)) ∨
      (pairs (realMat x) ∨ pairs ((realMat x)ᵀ)) := by
  rw [← seen_three_iff,← seen_four_iff]
  constructor
  · rintro ⟨V,hV,h⟩
    rcases family_two_support hV with ha|ha
    · exact Or.inl ⟨V,mem_filter.mpr ⟨hV,ha⟩,h⟩
    · exact Or.inr ⟨V,mem_filter.mpr ⟨hV,ha⟩,h⟩
  · rintro (⟨V,hV,h⟩|⟨V,hV,h⟩) <;> exact ⟨V,(mem_filter.mp hV).1,h⟩

end FiniteMath.Boundary.Links
end
