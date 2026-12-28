module

public import FiniteMath.FiniteLaw.JSSExtremizerAlphabet
public import FiniteMath.FiniteLaw.JSSShannonResidual

@[expose] public section

/-!
# The strict terminal-space input for sparse-to-dense reduction

This adapter supplies the exceptional family and a nonnegative probability
base strictly below the dominant base. The same base works for every
support-size cutoff C; no matrix complement estimate is an assumption.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι]
variable {w : ι → ℝ} {a : ι → ZMod q}

def geometricExceptional (μ : ZMod q → ℝ) (k : ℕ) :
    JSS.Shannon.Residual.ExceptionalFamily q :=
  fun _ _ _ S => HasZeroBlock S k ∨ HasCopyBlock μ S k

/-- Actual local extremizer estimates imply the terminal SpaceGap API.
The gap is uniform even before the dimension cutoff C is selected. -/
theorem alphabet_terminal_gap (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (ha : Function.Injective a)
    (hn : ∃ i j, w i ≠ w j) {k : ℕ} (hk : 0 < k) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      τ < max ((∑ i, if a i = 0 then w i else 0) ^ k) (∑ i, w i ^ (k + 1)) ∧
      ∀ C : ℕ, JSS.Shannon.Residual.SpaceGap w a k C τ
        (geometricExceptional (JSS.symbolMass w a) k) := by
  obtain ⟨η, hη, hgap⟩ := alphabet_subspace_uniform_gap hw hs ha hn k hk
  let M := max ((∑ i, if a i = 0 then w i else 0) ^ k) (∑ i, w i ^ (k + 1))
  obtain ⟨i, j, hij⟩ := hn
  let : Nonempty ι := ⟨i⟩
  have hM : 0 < M :=
    (sum_pos (fun i _ => pow_pos (hw i) _) univ_nonempty).trans_le (le_max_right _ _)
  refine ⟨max 0 (M - η), le_max_left _ _, max_lt_iff.mpr ⟨hM, by linarith⟩, ?_⟩
  intro C I _ _ _ S hdim hbad
  have hcod : k ≤ Module.finrank (ZMod q) ((I → ZMod q) ⧸ S) := by
    have h := S.finrank_quotient_add_finrank
    rw [Module.finrank_pi] at h
    omega
  have hz : ¬ HasZeroBlock S k := fun h => hbad (Or.inl h)
  have hb : ¬ HasCopyBlock (JSS.symbolMass w a) S k := fun h => hbad (Or.inr h)
  exact (hgap I S hcod hz hb).trans (le_max_right _ _)

end JSS.Extremizer
