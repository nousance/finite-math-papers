module

public import Review.ExpansionProof.BorderDet
public import Review.ExpansionProof.BorderStep

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset Filter
open scoped Classical

variable {m l p : ℕ}

/-- Starting at half the ambient size, the initial defect never exceeds
the number of remaining borders. A zero defect can grow to at most one.
A positive defect falls by one when both new vectors escape. -/
theorem border_defect [Fact p.Prime] (A : ZMatrix m (m+1))
    (hc : ∀ j, m / 2 ≤ j → ∀ h : j ≤ m,
      deficient p (lead A h) → escapes p (lead A h) (nextCol A h))
    (hr : ∀ j, m / 2 ≤ j → ∀ h : j < m,
      deficient p (lead A h.le)ᵀ → escapes p (lead A h.le)ᵀ (nextRow A h))
    (j : ℕ) (h₀ : m / 2 ≤ j) (hj : j ≤ m) :
    j ≤ (borderMod p (lead A hj)).rank + max 1 (m - j) := by
  induction j, h₀ using Nat.le_induction with
  | base => omega
  | succ j hj₀ ih =>
    have hj' : j < m := hj
    specialize ih hj'.le
    by_cases h : (borderMod p (lead A hj'.le)).rank < j
    · have hd := (deficient_iff_rank_lt _).mpr h
      have ht : deficient p (lead A hj'.le)ᵀ := by
        rw [deficient_iff_rank_lt]
        change (borderMod p (lead A hj'.le))ᵀ.rank < j
        rw [rank_transpose]
        exact h
      have hstep := border_step A hj' (hc j hj₀ hj'.le hd) (hr j hj₀ hj' ht)
      omega
    · have hstep := border_mono (p := p) A hj'
      omega

/-- At the last square at most one defect remains. The final independent
column repairs it whenever the prescribed test passes. -/
theorem border_finish (A : ZMatrix m (m+1)) (p : ℕ) (hp : p.Prime)
    (hc : ∀ j, m / 2 ≤ j → ∀ h : j ≤ m,
      deficient p (lead A h) → escapes p (lead A h) (nextCol A h))
    (hr : ∀ j, m / 2 ≤ j → ∀ h : j < m,
      deficient p (lead A h.le)ᵀ → escapes p (lead A h.le)ᵀ (nextRow A h)) :
    ¬ deficient p A := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  have hlt := (deficient_iff_rank_lt _).mp hd
  have hsq : (borderMod p (lead A le_rfl)).rank ≤ (borderMod p A).rank :=
    rank_submatrix_le (borderMod p A) id Fin.castSucc
  have he := hc m (Nat.div_le_self _ _) le_rfl
    ((deficient_iff_rank_lt _).mpr (hsq.trans_lt hlt))
  have hg : (borderMod p (lead A le_rfl)).rank < (borderMod p A).rank :=
    border_column A he
  have hb := border_defect A hc hr m (Nat.div_le_self _ _) le_rfl
  omega

end FiniteMath.Boundary
end
