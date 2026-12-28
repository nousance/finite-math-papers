module

public import FiniteMath.FiniteLaw.JSSShannonCountingMass
public import FiniteMath.FiniteLaw.JSSMultiplicityStrips

@[expose] public section

/-!
# Exact one-column masses for the intersection estimates

The full-matrix identities and independent-column factorization identify
the one-column masses by cancellation of a positive integer power.
-/

noncomputable section
namespace JSS.Shannon.Counting
open Finset Matrix JSS.Multiplicity
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]
    {w : ι → ℝ} {a : ι → F} {G : Finset F} {n k : ℕ}

theorem zero_columnMass (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hn : 0 < n) (Z : ZeroLabel n k) :
    columnMass w a (.inl Z : RowLabel G n k) =
      (∑ i, if a i = 0 then w i else 0)^k := by
  apply (pow_left_inj₀ (columnMass_nonneg w (fun i => (hpos i).le) a _)
    (pow_nonneg (sum_nonneg fun i _ => ite_nonneg (hpos i).le le_rfl) k) hn.ne').mp
  rw [← rowEvent_mass]
  exact (zeroLabel_mass (G := G) hpos hsum Z).trans (pow_mul _ k n)

theorem prop_columnMass (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a)
    (hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t)
    (hn : 0 < n) (P : PropLabel G n k) :
    columnMass w a (.inr P) = ∑ i, w i^(k+1) := by
  apply (pow_left_inj₀ (columnMass_nonneg w (fun i => (hpos i).le) a _)
    (sum_nonneg fun i _ => pow_nonneg (hpos i).le _) hn.ne').mp
  rw [← rowEvent_mass]
  exact propLabel_mass hpos hsum ha hG P

/-- Every actual row label has one-column mass at most the sharp corank base. -/
theorem columnMass_le_main_base (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a)
    (hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t)
    (hn : 0 < n) (L : RowLabel G n k) :
    columnMass w a L ≤ max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)) := by
  cases L with
  | inl Z =>
      rw [zero_columnMass hpos hsum hn Z]
      exact le_max_left _ _
  | inr P =>
      rw [prop_columnMass hpos hsum ha hG hn P]
      exact le_max_right _ _

end JSS.Shannon.Counting
