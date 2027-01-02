module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Review.BallsEntropyProof.Answer

@[expose] public section

/-! # An entropy inequality on binary words

Companion to Paper 8, Rank distance in regular binary matrices. U is a space of zero-sum vectors
and the bits of a word are independent with parameter p. The mean logarithm of the number of
binary words in the coset of a random word is at most the mean of log binom(a + 1, B), where a is
the dimension of U and B is binomial with parameters a + 1 and p. -/

noncomputable section
namespace FiniteMath.Verification.BallsEntropy
open Finset
open scoped Classical

/-- The probability of a word under independent bits of parameter p. -/
def prob {m : ℕ} (p : ℝ) (x : Fin m → Bool) : ℝ := ∏ i, if x i then p else 1 - p

/-- The number of binary words in x + U. -/
def count {m : ℕ} (U : Submodule ℝ (Fin m → ℝ)) (x : Fin m → Bool) : ℕ :=
  #{y : Fin m → Bool | (fun i => (if y i then (1 : ℝ) else 0) - if x i then (1 : ℝ) else 0) ∈ U}

/-- The mean of log binom(j, B) for B binomial with parameters j and p. -/
def mean (j : ℕ) (p : ℝ) : ℝ :=
  ∑ t ∈ range (j + 1), (j.choose t : ℝ) * p ^ t * (1 - p) ^ (j - t) * Real.log (j.choose t)

/-- U consists of all zero-sum vectors supported on J. -/
def AllOn {m : ℕ} (U : Submodule ℝ (Fin m → ℝ)) (J : Finset (Fin m)) : Prop :=
  ∀ u, u ∈ U ↔ (∑ i, u i = 0) ∧ ∀ i, i ∉ J → u i = 0

/-- The entropy inequality. -/
theorem entropy_le {η p : ℝ} (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) {m : ℕ}
    (U : Submodule ℝ (Fin m → ℝ)) (hU : ∀ u ∈ U, ∑ i, u i = 0) :
    ∑ x, prob p x * Real.log (count U x) ≤ mean (Module.finrank ℝ U + 1) p := (BallsEnt.bridge U p).trans_le (BallsEnt.entropy hη h0 h1 _ U hU rfl).1

/-- The loss outside the case of equality. -/
theorem entropy_loss {η p : ℝ} (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) {m : ℕ}
    (U : Submodule ℝ (Fin m → ℝ)) (hU : ∀ u ∈ U, ∑ i, u i = 0) (ha : 1 ≤ Module.finrank ℝ U)
    (hne : ¬ ∃ J : Finset (Fin m), #J = Module.finrank ℝ U + 1 ∧ AllOn U J) :
    ∑ x, prob p x * Real.log (count U x) ≤
      mean (Module.finrank ℝ U + 1) p - η ^ (Module.finrank ℝ U + 1) * Real.log 2 := (BallsEnt.bridge U p).trans_le (((BallsEnt.entropy hη h0 h1 _ U hU rfl).2 ha).resolve_left hne)

/-- The case of equality. -/
theorem entropy_eq (p : ℝ) {m : ℕ} (U : Submodule ℝ (Fin m → ℝ)) (J : Finset (Fin m))
    (hJ : #J = Module.finrank ℝ U + 1) (h : AllOn U J) :
    ∑ x, prob p x * Real.log (count U x) = mean (Module.finrank ℝ U + 1) p := (BallsEnt.bridge U p).trans ((BallsEnt.full_mean h p).trans (by rw [hJ]; rfl))

end FiniteMath.Verification.BallsEntropy
