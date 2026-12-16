module

public import FiniteMath.FiniteLaw.JSSTruncatedRows
public import FiniteMath.FiniteLaw.JSSWitness

@[expose] public section

/-!
# Width-specific inputs to lifted layout and graph counting
-/

namespace JSS
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

/-- All lengths are fixed before the layout is selected. The two hit thresholds
control the first quiet precision and a possible subsequent failure separately. -/
structure TruncationAt (w : ι → ℝ) (A : ι → ℤ_[q])
    (k r B L H₀ H₁ : ℕ) (δ h θ ρ : ℝ) (n : ℕ) : Prop where
  hs : n = r + firstLen δ r n + midLen δ n + midLen δ n
  hfirst : (n : ℝ) - δ * n / 4 ≤ firstLen δ r n
  hhalf : (n : ℝ) / 2 ≤ firstLen δ r n
  hLJ : L ≤ maxLevel δ h r n
  hJr : maxLevel δ h r n * r ≤ n
  hb : H₀ * q ^ (L*r) ≤ midLen δ n
  hstepSize : 2 * H₁ ≤ midLen δ n
  hquiet : ∀ V : Fin (midLen δ n) → G q L r,
    (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H₀ ≤ #{j | χ (V j) ≠ 1}) → Quiet w A ρ V
  hcases : ∀ V : Smooth.Blocks (G q (maxLevel δ h r n) r) (firstLen δ r n) (midLen δ n),
    Quiet w A ρ (reduceBlocks hLJ V).2.1 →
    peakMass w A (truncatedLaw w q δ h) V ≤
        (1+θ) / Fintype.card (G q (maxLevel δ h r n) r) ∨
      ∃ i : Fin (maxLevel δ h r n + 1),
        Charged w A (truncatedLaw w q δ h) θ ρ L
          (reduceBlocks (Nat.le_of_lt_succ i.isLt) V)
  hcharged : ∀ i ≤ maxLevel δ h r n,
    pr (Charged w A (truncatedLaw w q δ h) θ ρ L :
        Smooth.Blocks (G q i r) (firstLen δ r n) (midLen δ n) → Prop) ≤
      2 / (q : ℝ)^(B*n)
  hbad : ∀ E : LiftOrder n r (firstLen δ r n) (midLen δ n),
    hitMass (rowWeight w) (fun x => ¬rowTypical E (firstTypical w q δ h) x) ≤
      badCap q k δ h (firstLen δ r n)

variable {k r B L H₀ H₁ n : ℕ} {w : ι → ℝ} {A : ι → ℤ_[q]} {δ h θ ρ : ℝ}

/-- A finite charged-event estimate without an additional union over precisions. -/
theorem charged_from_blocks {i a b : ℕ}
    (hsmooth : pr (blockExcess w A (truncatedLaw w q δ h) θ ρ :
      Smooth.Blocks (G q i r) a b → Prop) ≤ 1 / (q : ℝ)^(B*n))
    (hrare : pr (fun V : Smooth.Blocks (G q i r) a b => Rare L V.2.1) ≤
       1 / (q : ℝ)^(B*n)) :
    pr (Charged w A (truncatedLaw w q δ h) θ ρ L :
        Smooth.Blocks (G q i r) a b → Prop) ≤ 2 / (q : ℝ)^(B*n) := by
  refine (charged_pr hsmooth hrare).trans_eq ?_
  rw [← add_div, one_add_one_eq_two]

/-- If a stronger cut on the first-mask mass is unnecessary, use a simpler
width exponent for the cost of one exceptional row. -/
theorem TruncationAt.bad_le_width (H : TruncationAt w A k r B L H₀ H₁ δ h θ ρ n)
    (hδ : 0 < δ) (hh : 0 < h) (E : LiftOrder n r (firstLen δ r n) (midLen δ n)) :
    hitMass (rowWeight w) (fun x => ¬rowTypical E (firstTypical w q δ h) x) ≤
      (q : ℝ) ^ (-(δ * k * h * n / 8)) := by
  refine (H.hbad E).trans ?_
  unfold badCap
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : q.Prime).one_le)
  linarith [mul_le_mul_of_nonneg_left H.hhalf (show 0 ≤ δ * (k : ℝ) * h by positivity)]

end
end JSS
