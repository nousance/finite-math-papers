module

public import FiniteMath.FiniteLaw.JSSMaskBase

@[expose] public section

/-!
# Weighted masks on three blocks

The first mask law μ can discard atypical strings. The middle and final
masks retain the full product law. Each target gets its original mass,
without normalization by the surviving probability in the first block.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {ι : Type} {b m : ℕ}

/-- Product law for a string of independent letters. -/
def maskWeight (w : ι → ℝ) (x : Fin b → ι) : ℝ := ∏ i, w (x i)

lemma maskWeight_nonneg {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) (x : Fin b → ι) :
    0 ≤ maskWeight w x :=
  prod_nonneg fun _ _ => hw _

lemma maskWeight_le_pow {w : ι → ℝ} {c : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, w x ≤ c) (x : Fin b → ι) : maskWeight w x ≤ c ^ b := by
  refine (prod_le_prod₀ (fun i _ => hw (x i)) (fun i _ => hc (x i))).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]

variable [Fintype ι]

lemma maskWeight_sum {w : ι → ℝ} (hsum : ∑ x, w x = 1) (b : ℕ) :
    ∑ x : Fin b → ι, maskWeight w x = 1 := by
  unfold maskWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin b => ι) (fun _ x => w x)]
  simp [hsum]

variable {q J r : ℕ} [Fact q.Prime]

/-- Quietness bounds exactly the Fourier multiplier of the middle mask. -/
theorem mask_spectrum (w : ι → ℝ) (a : ι → ℤ_[q]) (v : Fin b → G q J r)
    (χ : AddChar (G q J r) ℂ) :
    ‖∑ x, (maskWeight w x : ℂ) * χ (maskSum a v x)‖ = ∏ i, bias w a χ (v i) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin b => ι)
    (fun i x => (w x : ℂ) * χ ((PadicInt.toZModPow J (a x)).val • v i))
  simp only [bias, ← norm_prod, h, prod_mul_distrib, maskWeight, Complex.ofReal_prod,
    maskSum, Smooth.char_sum]

/-- The mass of the unshifted nonpivot sum at one target. -/
def blockMass (w : ι → ℝ) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (V : Smooth.Blocks (G q J r) m b) (z : G q J r) : ℝ :=
  ∑ x, ∑ y, ∑ t, μ x * maskWeight w y * maskWeight w t *
    flag (maskSum a V.1 x + maskSum a V.2.1 y + maskSum a V.2.2 t = z)

/-- A quiet graph with a target exceeding the prescribed relative density. -/
def blockExcess (w : ι → ℝ) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (θ ρ : ℝ) (V : Smooth.Blocks (G q J r) m b) : Prop :=
  Quiet w a ρ V.2.1 ∧ ∃ z, 1 + θ < Fintype.card (G q J r) * blockMass w a μ V z

end JSS
