module

public import Review.BinaryProductProof.ClassTables

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ProductClasses

open Matrix


/-- Both tables are basic and have real rank five. -/
theorem basic_rank_five :
    (Basic word ∧ realRank word = 5) ∧ (Basic isolated ∧ realRank isolated = 5) := by
  exact ⟨⟨basic_word,rank_word⟩,basic_isolated,rank_isolated⟩

#print axioms basic_rank_five

/-- The table for a word is the entry 148 and the table for an isolated point is the entry 149. -/
theorem catalogue_classes : Equivalent word class148 ∧ Equivalent isolated class149 := by
  exact ⟨same_148,same_149⟩

#print axioms catalogue_classes

/-- The two tables are not equivalent. -/
theorem different : ¬Equivalent word isolated := by
  exact apart

#print axioms different

/-- Pullagurla, page 12: the entry 148 "has rows `r₀, …, r₈` satisfying four additive row triples
`r₀ + rᵢ = rᵢ₊₄` (`i = 1, 2, 3, 4`)". For basic matrices this determines the class. -/
theorem property_148 {M : Table} (h : Basic M) : Equivalent word M ↔
    ∃ r : Equiv.Perm (Fin 9), ∀ i k : Fin 9, 1 ≤ i.val → i.val ≤ 4 → k.val = i.val + 4 →
      ∀ j, M (r 0) j + M (r i) j = M (r k) j := by
  exact indexed_148 h

#print axioms property_148

/-- Pullagurla, page 12: the entry 149 has rows `r₀, …, r₈` with `r₈ = (1, …, 1)`, "four
complementary row pairs `rᵢ + r₇₋ᵢ = r₈` (`i = 0, 1, 2, 3`), and the 16 columns restricted to rows
`(r₀, r₁, r₂, r₃)` forming a bijection onto `{0, 1}⁴`". This determines the class. -/
theorem property_149 {M : Table} : Equivalent isolated M ↔
    ∃ r : Equiv.Perm (Fin 9), (∀ j, M (r 8) j = 1) ∧
      (∀ i k : Fin 9, i.val ≤ 3 → k.val = 7 - i.val → ∀ j, M (r i) j + M (r k) j = M (r 8) j) ∧
      ∀ w : Fin 4 → Fin 2, ∃! j, ∀ i : Fin 4, M (r (i.castAdd 5)) j = (w i).val := by
  exact indexed_149

#print axioms property_149

/-- The marked cells are ones, five in the first table and eight in the second, and no two of them
lie in an all-one rectangle. -/
theorem marked_cells :
    ({p : Fin 9 × Fin 16 | wordCells p.1 p.2}.ncard = 5 ∧
      (∀ i x, wordCells i x → word i x = 1) ∧
      ∀ i x i' x', wordCells i x → wordCells i' x' → (i, x) ≠ (i', x') →
        word i x' = 0 ∨ word i' x = 0) ∧
    ({p : Fin 9 × Fin 16 | isolatedCells p.1 p.2}.ncard = 8 ∧
      (∀ i x, isolatedCells i x → isolated i x = 1) ∧
      ∀ i x i' x', isolatedCells i x → isolatedCells i' x' → (i, x) ≠ (i', x') →
        isolated i x' = 0 ∨ isolated i' x = 0) := by
  exact cells

#print axioms marked_cells

end FiniteMath.Verification.ProductClasses
end
