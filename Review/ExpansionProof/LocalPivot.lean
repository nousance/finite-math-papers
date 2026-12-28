module

public import Review.ExpansionProof.LocalRank

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open scoped Classical

variable {m l t a b s s' : ℕ}

open scoped Matrix

private theorem local_span_restrict {x : Sample (m+1) l} {i : Fin (m+1)}
    {I : Finset (Fin (m+1))} (hi : i ∉ I) {v : Fin l → ℝ}
    (hv : v ∈ localSpan x I) (J : Finset (Fin l)) :
    (fun j : ↥J => v j.val) ∈ Submodule.span ℝ
      (Set.range ((realMat (dropRow i x)).submatrix id (fun j : ↥J => j.val)).row) := by
  unfold localSpan at hv
  induction hv using Submodule.span_induction with
  | mem y h =>
    obtain ⟨k, hk, rfl⟩ := h
    have hki : k ≠ i := by rintro rfl; exact hi hk
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hki
    exact Submodule.subset_span ⟨q, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add v w _ _ hv hw => exact Submodule.add_mem _ hv hw
  | smul c v _ hv => exact Submodule.smul_mem _ c hv

/-- Restricting to any columns preserves the pivot's dependence. Therefore
a witness on the opposite side survives restoration with its entire defect. -/
theorem local_restore_cols {x : Sample (m+1) l} {i : Fin (m+1)}
    {I : Finset (Fin (m+1))} (hi : i ∉ I) (hp : (realMat x).row i ∈ localSpan x I)
    (hd : rowLocal b s (transpose (dropRow i x))) :
    rowLocal b s (transpose x) := by
  obtain ⟨J, hJ, hr⟩ := hd
  refine ⟨J, hJ, le_trans (Nat.add_le_add_right ?_ b) hr⟩
  let B := (realMat x).submatrix id (fun j : ↥J => j.val)
  let C := (realMat (dropRow i x)).submatrix id (fun j : ↥J => j.val)
  change Bᵀ.rank ≤ Cᵀ.rank
  rw [Matrix.rank_transpose, Matrix.rank_transpose,
    ← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  by_cases h : k = i
  · subst k
    exact local_span_restrict hi hp J
  · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq h
    exact Submodule.subset_span ⟨q, rfl⟩

private theorem local_span_agree {x : Sample m l} {I : Finset (Fin m)}
    {v : Fin l → ℝ} (hv : v ∈ localSpan x I) {j j' : Fin l}
    (h : ∀ k ∈ I, x j k = x j' k) : v j = v j' := by
  unfold localSpan at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    change (letter (x j k) : ℝ) = (letter (x j' k) : ℝ)
    rw [h k hk]
  | zero => rfl
  | add v w _ _ hv hw => exact congrArg₂ (· + ·) hv hw
  | smul c v _ hv => exact congrArg (c * ·) hv

private theorem local_letter_injective : Function.Injective letter := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

/-- The real dependence determines a finite lookup table on ternary
patterns. Repeated patterns cannot give different predicted values. -/
theorem local_forecast {x : Sample (m+1) l} {i : Fin (m+1)}
    {I : Finset (Fin (m+1))} (hsize : I.card ≤ s) (hi : i ∉ I)
    (hp : (realMat x).row i ∈ localSpan x I) :
    ∃ (w : Fin s → Fin (m+1)) (f : Word s → Fin 3),
      transpose x i = forecast i w f (dropRow i x) := by
  obtain ⟨e⟩ : Nonempty (↥I ↪ Fin s) := Function.Embedding.nonempty_of_card_le (by simpa)
  let w := Function.extend e (fun k : ↥I => k.val) (fun _ => i)
  let code : Fin l → Word s := fun j k =>
    Fin.insertNth (α := fun _ => Fin 3) i 0 (dropRow i x j) (w k)
  have hcode (j : Fin l) (k : ↥I) : code j (e k) = x j k.val := by
    unfold code w
    rw [e.injective.extend_apply]
    have hki : k.val ≠ i := fun h => hi (h ▸ k.property)
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hki
    rw [← hq, Fin.insertNth_apply_succAbove]
    rfl
  refine ⟨w, ?_⟩
  change ∃ f : Word s → Fin 3, transpose x i = f ∘ code
  rw [← Function.factorsThrough_iff]
  intro j j' hj
  have h : ∀ k ∈ I, x j k = x j' k := by
    intro k hk
    exact (hcode j ⟨k, hk⟩).symm.trans ((congrFun hj (e ⟨k, hk⟩)).trans (hcode j' ⟨k, hk⟩))
  have he : (letter (x j i) : ℝ) = (letter (x j' i) : ℝ) := local_span_agree hp h
  apply local_letter_injective
  exact Int.cast_injective he

end FiniteMath.Boundary
end
