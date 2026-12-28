module

public import Mathlib.Algebra.Field.ZMod
public import Review.ExpansionProof.BorderDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset Filter
open scoped Classical

variable {m l p : ℕ}

/-- Reduction of an integer matrix modulo p. -/
def borderMod (p : ℕ) (A : ZMatrix m l) : Matrix (Fin m) (Fin l) (ZMod p) :=
  A.map (Int.castRingHom (ZMod p))

theorem border_kills_iff {v : Fin m → ℤ} {A : ZMatrix m l} :
    kills p v A ↔ (fun i => (v i : ZMod p)) ᵥ* borderMod p A = 0 := by
  simp [kills, ← ZMod.intCast_zmod_eq_zero_iff_dvd, funext_iff, vecMul,
    dotProduct, borderMod]

theorem deficient_iff_rank_lt [Fact p.Prime] (A : ZMatrix m l) :
    deficient p A ↔ (borderMod p A).rank < m := by
  constructor
  · rintro ⟨v, ⟨c, hc⟩, hv⟩
    by_contra! h
    have hr : (borderMod p A).rank = Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact le_antisymm (rank_le_height _) h
    obtain ⟨y, hy⟩ := (mulVec_surjective_iff_rank_eq_card (M := borderMod p A)).mpr hr
      (fun i => (c i : ZMod p))
    have hc' : (fun i => (v i : ZMod p)) ⬝ᵥ (fun i => (c i : ZMod p)) = 1 := by
      simpa [dotProduct, sub_eq_zero] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
    rw [← hy, dotProduct_mulVec, border_kills_iff.mp hv, zero_dotProduct] at hc'
    exact zero_ne_one hc'
  · intro h
    have hker : (borderMod p A)ᵀ.mulVecLin.ker ≠ ⊥ := by
      intro e
      have he := (borderMod p A)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      rw [e, finrank_range_mulVecLin, rank_transpose] at he
      simp at he
      exact h.ne he
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose] at hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    change x i ≠ 0 at hi
    choose v hv using fun i => ZMod.intCast_surjective (x i)
    choose c hc using fun j => ZMod.intCast_surjective ((Pi.single i (x i)⁻¹ : Fin m → ZMod p) j)
    refine ⟨v, ⟨c, ?_⟩, border_kills_iff.mpr ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
        sub_eq_zero, Int.cast_sum]
      simp only [Int.cast_mul, hv, hc]
      exact (dotProduct_single x (x i)⁻¹ i).trans (mul_inv_cancel₀ hi)
    · simpa only [hv] using hx

/-- A scalar witness separating the last column from the old column space
forces strict rank growth. -/
theorem border_rank_increases {K : Type} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin (m+1)) K)
    (v : Fin n → K) (hv : v ᵥ* B.submatrix id Fin.castSucc = 0)
    (hn : v ⬝ᵥ B.col (Fin.last m) ≠ 0) :
    (B.submatrix id Fin.castSucc).rank < B.rank := by
  rw [← finrank_span_range_col, ← finrank_span_range_col]
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, rfl⟩
  · intro h
    have hmem := h (Submodule.subset_span (Set.mem_range_self (f := B.col) (Fin.last m)))
    rw [← range_mulVecLin] at hmem
    obtain ⟨x, hx⟩ := hmem
    apply hn
    rw [← hx, mulVecLin_apply, dotProduct_mulVec, hv, zero_dotProduct]

end FiniteMath.Boundary
end
