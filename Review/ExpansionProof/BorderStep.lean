module

public import Review.ExpansionProof.BorderRank

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset Filter
open scoped Classical

variable {m l p : ℕ}

private theorem border_dot_ne {v y : Fin m → ℤ} (h : ¬ (p : ℤ) ∣ ∑ i, v i * y i) :
    (fun i => (v i : ZMod p)) ⬝ᵥ (fun i => (y i : ZMod p)) ≠ 0 := by
  simpa [dotProduct, ← ZMod.intCast_zmod_eq_zero_iff_dvd] using h

/-- Growth from adjoining one column separated by a modular left normal. -/
theorem border_column [Fact p.Prime] (A : ZMatrix m (m+1)) (h : escapes p
    (A.submatrix id Fin.castSucc) (A.col (Fin.last m))) :
    (borderMod p (A.submatrix id Fin.castSucc)).rank < (borderMod p A).rank := by
  obtain ⟨v, _, hv, hn⟩ := h
  exact border_rank_increases (borderMod p A) (fun i => (v i : ZMod p))
    (border_kills_iff.mp hv) (border_dot_ne hn)

private theorem border_snoc {K : Type} [Field K] (v : Fin m → K) (w : Fin (m+1) → K) :
    Fin.snoc (α := fun _ => K) v 0 ⬝ᵥ w = v ⬝ᵥ (fun i => w i.castSucc) := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    zero_mul, add_zero]

/-- Appending a zero to the right normal ignores the corner entry. -/
theorem border_row [Fact p.Prime] (B : ZMatrix (m+1) (m+1))
    (h : escapes p (B.submatrix Fin.castSucc Fin.castSucc)ᵀ
      (fun i => B (Fin.last m) i.castSucc)) :
    (borderMod p (B.submatrix Fin.castSucc id)).rank < (borderMod p B).rank := by
  obtain ⟨v, _, hv, hn⟩ := h
  rw [← rank_transpose, ← rank_transpose (borderMod p B)]
  apply border_rank_increases (borderMod p B)ᵀ
    (Fin.snoc (α := fun _ => ZMod p) (fun i => (v i : ZMod p)) 0)
  · ext j
    rw [vecMul_apply, border_snoc]
    exact congrFun (border_kills_iff.mp hv) j
  · rw [border_snoc]
    exact border_dot_ne hn

theorem border_step [Fact p.Prime] (A : ZMatrix m (m+1)) {j : ℕ} (hj : j < m)
    (hc : escapes p (lead A hj.le) (nextCol A hj.le))
    (hr : escapes p (lead A hj.le)ᵀ (nextRow A hj)) :
    (borderMod p (lead A hj.le)).rank + 2 ≤ (borderMod p (lead A hj)).rank := by
  let B := lead A hj
  have h₁ := border_column (p := p) (B.submatrix Fin.castSucc id) hc
  have h₂ := border_row (p := p) B hr
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt h₁) h₂)

theorem border_mono [Fact p.Prime] (A : ZMatrix m (m+1)) {j : ℕ} (hj : j < m) :
    (borderMod p (lead A hj.le)).rank ≤ (borderMod p (lead A hj)).rank :=
  rank_submatrix_le (borderMod p (lead A hj)) Fin.castSucc Fin.castSucc

end FiniteMath.Boundary
end
