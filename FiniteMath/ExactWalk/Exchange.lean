module

public import FiniteMath.ExactWalk.ExchangeEstimate
public import FiniteMath.ExactWalk.Fourth

@[expose] public section

/-!
# Exchange comparison

Each binary direction in the final block allows one middle column
to remain in the Fourier product during inversion.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I] {k r n : ℕ} {p : ℝ}

/-- The same choice of middle columns works for all targets. Its size
equals the rank of the residual parity vectors. -/
theorem exchange_retained (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (a : I → Fin k → ℤ) (e : Split I k r n)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (d : Fin n → Fin r → Bit)
    (hd : ∀ i, bitSum (middle e (residue 2 ∘ a)) (d i) = right e (residue 2 ∘ a) i)
    : ∃ U : Finset (Fin r), U.card = parityRank a e ∧
      (∀ s, (2:ℝ)^k * (bitCount a s / 2 ^ Fintype.card I) ≤ returnMass p (retained e U a)) ∧
      returnMass p (retained e U a) ≤ returnMass p (right e a) ∧
      (1 - 2*p) ^ (k+r-parityRank a e) * returnMass p (retained e U a) ≤ returnMass p a := by
  obtain ⟨U, hU, hu⟩ := fourth_bound hp hle d
  rw [exchange_rank_eq a e hF d hd, ← hU]
  refine ⟨U, rfl, ?_, return_append_le hp hle _ _, ?_⟩
  · intro s
    apply retained_count a e U s
    simpa only [Fintype.card_fun, Bit, ZMod.card] using
      (exchange_phase hp hle e (residue 2 ∘ a) hE d hd U hu (residue 2 s))
  · simpa only [Fintype.card_fin] using restore_retained hp hle a e U

/-- Restoring the omitted columns costs one zero-step factor per column. -/
theorem exchange_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (a : I → Fin k → ℤ) (e : Split I k r n)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (d : Fin n → Fin r → Bit)
    (hd : ∀ i, bitSum (middle e (residue 2 ∘ a)) (d i) = right e (residue 2 ∘ a) i)
    (s : Fin k → ℤ) :
    (1 - 2*p) ^ (k+r-parityRank a e) * (2:ℝ)^k * (bitCount a s / 2 ^ Fintype.card I) ≤
      returnMass p a := by
  obtain ⟨_, _, hc, _, hr⟩ := exchange_retained hp hle a e hE hF d hd
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc s) (pow_nonneg (by linarith) _)).trans hr

end LazyWalk.Exact
