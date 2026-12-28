module

public import Review.CubeSectionThresholdProof.Width
public import Review.CubeSectionThresholdProof.Locality
public import Review.CubeSectionThresholdProof.TestLocality
public import Review.CubeSectionThresholdProof.IntegerTests
public import Review.CubeSectionThresholdProof.Circuits

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds

open Finset
open scoped Classical

/-- The number of `x ∈ {0,1}^k` that pass every test `c_{j,0} + c_{j,1} x₁ + ⋯ + c_{j,k} x_k ∈
{0, c_{j,k+1}}` of the string. -/
def solutionCount {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : ℕ :=
  #(univ.filter fun x : Fin k → Bool => ∀ j,
    coeff z j 0 + ∑ i : Fin k, coeff z j (Fin.castSucc i).succ * (x i).toNat = 0 ∨
    coeff z j 0 + ∑ i : Fin k, coeff z j (Fin.castSucc i).succ * (x i).toNat = coeff z j (Fin.last (k+1)))

/-- Lemma 2.1: a test with at least two nonzero coefficients passes with probability at most `3/4`, and
the probability tends to zero with the number of nonzero coefficients: for every `α > 0` there is `w`
such that every test with more than `w` nonzero coefficients passes with probability less than `α`. -/
theorem width :
    (∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ), 2 ≤ #(univ.filter fun i => c i ≠ 0) →
      (passCount c₀ c : ℝ) ≤ 3/4 * 2^r) ∧
    ∀ α : ℝ, 0 < α → ∃ w : ℕ, ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ),
      w < #(univ.filter fun i => c i ≠ 0) → (passCount c₀ c : ℝ) < α * 2^r := by
  exact Thr.width_proof

#print axioms width

/-- Theorem 12.2: for every width `w` and threshold `0 < α ≤ 1` some `s ≥ 1` decides it. -/
theorem locality (w : ℕ) {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) : ∃ s, 1 ≤ s ∧ Local w α s := by
  exact Thr.locality_proof w h₀ h₁

#print axioms locality

/-- Theorem 12.3: if every test with more than `w` nonzero coefficients passes with probability
less than `α`, and `s ≥ 1` decides `α` for width `w`, then a system of tests on `k` variables has at
least `α 2^k` solutions exactly when each subsystem of at most `s` tests has. By `width` and `locality`
there are such `w` and `s` for every `α`. -/
theorem test_locality {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) {w : ℕ}
    (hw : ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ), w < #(univ.filter fun i => c i ≠ 0) →
      (passCount c₀ c : ℝ) < α * 2^r)
    {s : ℕ} (hs : 1 ≤ s) (hl : Local w α s) {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) :
    α * 2^k ≤ systemCount a b univ ↔ ∀ T : Finset (Fin m), #T ≤ s → α * 2^k ≤ systemCount a b T := by
  exact Thr.test_locality_proof h₀ h₁ hw hs hl a b

#print axioms test_locality

/-- Section 12.3: every test with real coefficients has the same solutions as a test with integer
coefficients and the values `0` and `e ≥ 1`, of the form that the strings encode. -/
theorem integer_tests {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) :
    ∃ (d₀ : ℤ) (d : Fin k → ℤ) (e : ℤ), 1 ≤ e ∧ ∀ x : Fin k → Bool,
      (c₀ + ∑ i, c i * (x i).toNat = 0 ∨ c₀ + ∑ i, c i * (x i).toNat = 1) ↔
      (d₀ + ∑ i, d i * (x i).toNat = 0 ∨ d₀ + ∑ i, d i * (x i).toNat = e) := by
  exact Thr.integer_tests_proof c₀ c

#print axioms integer_tests

/-- Theorem 1.5, second item: for `0 < α ≤ 1` there are `h` and `e` such that for all `k, m, L ≥ 1`
a circuit of depth at most `h` and size at most `N^e`, with `N = m (k+2) L` input bits, accepts
exactly the strings that encode a system of `m` tests on `k` variables with at least `α 2^k`
solutions. -/
theorem circuits {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) : ∃ h e : ℕ, ∀ k m L : ℕ, 1 ≤ k → 1 ≤ m → 1 ≤ L →
    ∃ C : Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
      ∀ z, C.eval z = true ↔ Encodes z ∧ α * 2^k ≤ solutionCount z := by
  obtain ⟨h, e, H⟩ := Thr.circuits_proof h₀ h₁
  refine ⟨h, e, fun k m L hk hm hL => ?_⟩
  obtain ⟨C, hd, hs, hC⟩ := H k m L hk hm hL
  have hsol : ∀ z : Fin (m * (k+2) * L) → Bool, solutionCount z = Thr.solCount z := fun z => by
    unfold solutionCount Thr.solCount
    rfl
  exact ⟨C, hd, hs, fun z => by rw [hsol z]; exact hC z⟩

#print axioms circuits

end FiniteMath.Verification.CubeSectionThresholds
