module

public import FiniteMath.Corank.Corner

@[expose] public section

/-!
# Returning to the square count

The pivot and the two real-compatible lists of length j inject into Boolean squares of
order t+j and real rank at most t. This is why stopping the reverse sum is useful.
-/

noncomputable section
namespace CorankLog
open Matrix Corner
open scoped Classical

variable {t j : ℕ}

abbrev Base (t : ℕ) := {U : Square t // (bits ℝ U).det ≠ 0}
abbrev Seed (U : Base t) (j : ℕ) := Pairs (binary (bits ℝ U.val)⁻¹) j j

private def blocks (U : Base t) (z : Seed U j) :
    Matrix (Fin t ⊕ Fin j) (Fin t ⊕ Fin j) Bool :=
  fromBlocks (Matrix.of U.val) (Matrix.of fun i k => z.val.2 k i)
    (Matrix.of z.val.1) (Matrix.of fun i k =>
      decide (pair (bits ℝ U.val)⁻¹ (z.val.1 i) (z.val.2 k) = 1))

private def assemble (U : Base t) (z : Seed U j) : Square (t+j) :=
  (blocks U z).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private lemma assemble_rank (U : Base t) (z : Seed U j) :
    (bits ℝ (assemble U z)).rank ≤ t := by
  let A := bits ℝ U.val
  let Y : Matrix (Fin j) (Fin t) ℝ := Matrix.of fun i k => if z.val.1 i k then 1 else 0
  let X : Matrix (Fin t) (Fin j) ℝ := Matrix.of fun i k => if z.val.2 k i then 1 else 0
  let e : Fin (t+j) ≃ Fin t ⊕ Fin j := finSumFinEquiv.symm
  have he : bits ℝ (assemble U z) =
      (fromRows A Y * fromCols 1 (A⁻¹ * X)).submatrix e e := by
    rw [fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr U.property), Matrix.one_mul,
      ← Matrix.mul_assoc]
    ext i k
    change (if blocks U z (e i) (e k) then (1:ℝ) else 0) =
      fromBlocks A X Y (Y * A⁻¹ * X) (e i) (e k)
    cases e i <;> cases e k
    · rfl
    · rfl
    · rfl
    · rename_i a b
      change (if decide (pair A⁻¹ (z.val.1 a) (z.val.2 b) = 1) then (1:ℝ) else 0) =
        pair A⁻¹ (z.val.1 a) (z.val.2 b)
      rcases (show pair A⁻¹ (z.val.1 a) (z.val.2 b) = 0 ∨
          pair A⁻¹ (z.val.1 a) (z.val.2 b) = 1 from z.property a b) with h | h <;> simp [h]
  rw [he, rank_submatrix]
  exact (rank_mul_le_left _ _).trans ((fromRows A Y).rank_le_card_width.trans (by simp))

private lemma assemble_inj {U V : Base t} {z : Seed U j} {w : Seed V j}
    (h : assemble U z = assemble V w) :
    (⟨U,z⟩ : Σ T : Base t, Seed T j) = ⟨V,w⟩ := by
  have he (i k : Fin t ⊕ Fin j) : blocks U z i k = blocks V w i k := by
    have hh := congrFun (congrFun h (finSumFinEquiv i)) (finSumFinEquiv k)
    simpa only [assemble, Matrix.submatrix_apply, Equiv.symm_apply_apply] using hh
  have hu : U = V := Subtype.ext (funext fun i => funext fun k => he (.inl i) (.inl k))
  subst V
  have hz : z = w := Subtype.ext (Prod.ext
    (funext fun i => funext fun k => he (.inr i) (.inl k))
    (funext fun k => funext fun i => he (.inl i) (.inr k)))
  rw [hz]

/-- Sum over all invertible real pivots on fixed positions. -/
theorem seed_le (t j : ℕ) :
    (∑ U : Base t, (Nat.card (Seed U j) : ℝ)) ≤
      (Nat.card {W : Square (t+j) // (bits ℝ W).rank ≤ t} : ℝ) := by
  let f : (Σ U : Base t, Seed U j) → {W : Square (t+j) // (bits ℝ W).rank ≤ t} :=
    fun z => ⟨assemble z.1 z.2, assemble_rank z.1 z.2⟩
  rw [← Nat.cast_sum, ← Nat.card_sigma]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective f
    (fun _ _ he => assemble_inj (congrArg Subtype.val he)))

end CorankLog
