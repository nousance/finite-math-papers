module

public import Review.ExpansionProof.LiftCount
public import Review.ExpansionProof.LiftFormulaDefs

@[expose] public section

/-! # Evaluating the signed lift count from a table of core counts

Each row contributes at a single support size and a single reduced
defect. The outer sum excludes defects larger than the original defect.
The binomial coefficient automatically excludes oversized supports.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Finset Correction
open scoped Classical

variable {m d : ℕ}

/-- A table entry indexed by defect and support, evaluated on a proposed core. -/
def row (r₀ s₀ u s r : ℕ) : ℕ := if s = s₀ ∧ r = r₀ then u else 0

def rowCounts : ℕ → ℕ → ℕ :=
  row 1 5 80 + row 2 6 1440 + row 3 7 13440 + row 4 8 26880 +
    row 2 8 26880 + row 3 8 161280

def total (m d : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ r ∈ range (d + 1), 2 ^ (d - r) * Nat.stirlingSecond m (m - d + r) *
    ∑ s ∈ range (m - d + r + 1), (m - d + r).choose s * f s r

theorem total_add (m d : ℕ) (f g : ℕ → ℕ → ℕ) :
    total m d (f + g) = total m d f + total m d g := by
  simp only [total, Pi.add_apply, mul_add, sum_add_distrib]

theorem sum_row (k r r₀ s₀ u : ℕ) :
    (∑ s ∈ range (k + 1), k.choose s * row r₀ s₀ u s r) =
      if r = r₀ then k.choose s₀ * u else 0 := by
  by_cases hr : r = r₀
  · simp only [row, hr, and_true, ite_true, mul_ite, mul_zero, sum_ite_eq', mem_range]
    split
    · rfl
    · rename_i h
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  · simp [row, hr]

theorem total_row (m d r s u : ℕ) : total m d (row r s u) = term m d r s u := by
  simp only [total, sum_row, mul_ite, mul_zero, sum_ite_eq', mem_range, Nat.lt_succ_iff, term]

theorem total_rowCounts (m d : ℕ) : total m d rowCounts = sixRows m d := by
  simp only [rowCounts, total_add, total_row, sixRows]

theorem card_spanned_of_counts (hc : ∀ s r, (cores s r).card = rowCounts s r)
    {m d : ℕ} (h : d ≤ m) :
    (spanned m d).card = sixRows m d := by
  rw [card_spanned h, ← total_rowCounts]
  simp only [hc, total]

theorem sixRows_of_lt (h : m < d) : sixRows m d = 0 := by
  have hz (r s u : ℕ) (hrs : r < s) : term m d r s u = 0 := by
    simp [term, Nat.sub_eq_zero_of_le h.le, Nat.choose_eq_zero_of_lt hrs]
  rw [sixRows, hz 1 5 _ (by decide), hz 2 6 _ (by decide), hz 3 7 _ (by decide),
    hz 4 8 _ (by decide), hz 2 8 _ (by decide), hz 3 8 _ (by decide)]

theorem spanned_empty_of_lt (h : m < d) : spanned m d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro V hv
  have := (mem_spanned.mp hv).2.1
  omega

end FiniteMath.Boundary.Expansion.Lift
end
