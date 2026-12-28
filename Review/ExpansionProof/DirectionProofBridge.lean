module

public import Review.ExpansionProof.GainOrientation
public import Review.ExpansionProof.Direction

@[expose] public section

/-! # Real subspace and grid versions of the quotient-direction tests -/

noncomputable section
namespace FiniteMath.Boundary.DirectionProof

open Core Finset
open scoped Classical

variable {m k : ℕ}

theorem copy_span (C : SignedCopy m k) :
    Submodule.span ℝ (Set.range (fun u : Fin k → ℝ =>
      fun i => (if C.orient i then (1:ℝ) else -1) * u (C.block i))) = C.space := by
  change Submodule.span ℝ (C.space : Set (Fin m → ℝ)) = C.space
  exact Submodule.span_eq _

theorem sign_span (V : Space m) :
    Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1} = signSpan V := by
  unfold signSpan
  congr 1
  ext x
  constructor
  · rintro ⟨hv, hs⟩
    let y := fun i => decide (x i = 1)
    have he : signs y = x := by
      funext i
      rcases hs i with h | h <;>
        norm_num [signs, sign, FiniteMath.Review.ExpansionGeometry.sign, y, h]
    exact ⟨y, mem_accepted.mpr (he.symm ▸ hv), he⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_accepted.mp hy, fun i => sign_cases (y i)⟩

theorem ternary_span (V : Space m) :
    Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1} =
      Expansion.gridSpan true V := by
  unfold Expansion.gridSpan
  congr 1
  ext x
  constructor
  · rintro ⟨hv, ht⟩
    have he (i) : ∃ z : Fin 3, (letter z : ℝ) = x i := by
      rcases ht i with h | h | h
      · exact ⟨0, by norm_num [letter, h]⟩
      · exact ⟨1, by norm_num [letter, h]⟩
      · exact ⟨2, by norm_num [letter, h]⟩
    choose y hy using he
    have he' : Expansion.wordVec y = x := funext hy
    exact ⟨y, ⟨Or.inl rfl, he'.symm ▸ hv⟩, he'⟩
  · rintro ⟨y, ⟨_, hy⟩, rfl⟩
    exact ⟨hy, SignedCopy.wordVec_ternary y⟩

theorem reverse_iff (C : SignedCopy m k) (a b : Word m) :
    a = C.reverse b ↔ ∀ i, (a i).val + (b i).val = C.blockMax b (C.block i) := by
  constructor
  · rintro rfl i
    exact Nat.sub_add_cancel (C.le_blockMax b i)
  · intro h
    funext i
    apply Fin.ext
    change (a i).val = C.blockMax b (C.block i) - (b i).val
    rw [← h, Nat.add_sub_cancel]

end FiniteMath.Boundary.DirectionProof
end
