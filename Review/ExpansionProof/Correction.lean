module

public import Review.ExpansionProof.CorrectionAsymptotic
public import Review.ExpansionProof.CorrectionSixth
public import Review.ExpansionProof.Direction
public import Review.ExpansionProof.LiftSix

@[expose] public section

/-! # Corollary 13 and its fair-sign specialization

The full varying-law bound is `corollary_thirteen`, or `sequence` for a
given pair of parameter sequences. The signed lift classification yields
the polynomial for fair signs. All probabilistic conclusions use only
the finite expansion. The finite sums and polynomial identities hold
without a probabilistic hypothesis.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Filter Asymptotics Finset Core
open scoped Classical

variable {m k d j : ℕ}

theorem directions (C : SignedCopy m k) :
    2 * r C.space + 1 = (∏ i, (2^C.size i - 1)) ∧
    2 * (extra C.space).card + 2 * (∏ i, (2^C.size i - 1)) =
      (∏ i, (3^C.size i - 2^C.size i)) + 1 := by
  rw [r_copy, extra_copy]
  exact ⟨C.card_incident, C.card_extra⟩

theorem correction_eq_polynomial (d j m : ℕ) (e : ℝ) :
    correction d j m (m+j) 0 0 e = cutoff d ^ (m+j) * polynomial d j m e :=
  correction_polynomial rfl (Lift.card_spanned_eq_sixRows m d) e

theorem polynomial_two (n : ℕ) (e : ℝ) :
    polynomial 2 0 n e = Sixth.sixthCoeff n e := by
  rw [polynomial, ← Lift.card_spanned_eq_sixRows, coeff_two]

theorem fair_polynomial (hexp : FiniteExpansion) (hd : 0 < d) (hj : 2 ≤ d+j) :
    FairPolynomial d j :=
  fair_of_counts hexp hd hj (fun _ h => Lift.card_spanned_six h)

theorem after_strict (hexp : FiniteExpansion) (hd : 0 < d) (hj : 2 ≤ d+j) :
    ((fun n => tailR d j n 0 0) ~[atTop] leading d j) ∧
    ((fun n => pointR d j n 0 0) ~[atTop] leading d j) :=
  (fair_polynomial hexp hd hj).after_strict hd

end FiniteMath.Boundary.Expansion.Correction
end
