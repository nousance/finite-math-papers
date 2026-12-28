module

public import Review.CubeSectionLanguageProof.CocloneHard

@[expose] public section

/-! # Counts of formulas over a co-clone: the proofs

The definitions are those of `Challenge.lean`, in `CubeSectionLanguageProof/CocloneStatement.lean`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionCoclones

open Finset Filter Real Matrix
open scoped Classical

/-- Post's classification, in the form of `PostCase`. -/
theorem post_case : PostCase := Post.postCase

#print axioms post_case

/-- Corollary 11.7, first item: if `C` contains `x + y + z`, every count of `Inv C` is zero or a
power of two. -/
theorem xor_case (C : ∀ m, Set (Operation m)) (hC : IsClone C) (h : minority ∈ C 3) (k : ℕ) :
    ∀ q ∈ counts (Inv C) k, q = 0 ∨ ∃ e : ℕ, q = 2^e := by
  have _ := hC
  exact Bridge.xor_case_proof C h k

#print axioms xor_case

/-- Corollary 11.7, second item: if `C` contains `maj`, every count of `Inv C` on `k` variables is a
count of `𝒦₂` on `k` variables, each count at least `α 2^k` is a sum of at most `4^t` powers of two,
and for `2^(-d-1) < α ≤ 2^(-d)` there are `O(k^(2^d-1))` such counts. -/
theorem maj_case (C : ∀ m, Set (Operation m)) (hC : IsClone C) (h : maj ∈ C 3) :
    (∀ k, counts (Inv C) k ⊆ counts clauses2 k) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q →
      IsPowerSum (4^steps α) q) ∧
    ∀ (d : ℕ) (α : ℝ), 1 < α * 2^(d+1) → α * 2^d ≤ 1 →
      ∃ K : ℕ, ∀ᶠ k in atTop, {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^(2^d-1) := by
  have _ := hC
  exact Bridge.maj_case_proof C h

#print axioms maj_case

/-- A step of Corollary 11.7, third item, the part after Post's classification: if `C` lies in one of
the five clones, `Inv C` contains a relation of arity at most four without (CA), and for some
`b ∈ {1,2}` the counts on `k + b` variables in `[2^k, 2^(k+b)]` outgrow every power of `k`. -/
theorem five_case (C : ∀ m, Set (Operation m)) (hC : IsClone C) (h : InFive C) :
    (∃ R ∈ Inv C, R.arity ≤ 4 ∧ ¬ CA {R}) ∧
    ∃ b : ℕ, (b = 1 ∨ b = 2) ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts (Inv C) (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := Bridge.five_case_proof C hC h

#print axioms five_case

/-- Corollary 11.7, third item: if `C` contains neither `maj` nor `x + y + z`, then `Inv C` contains a
relation of arity at most four without (CA), and for some `b ∈ {1,2}` the counts on `k + b` variables
in `[2^k, 2^(k+b)]` outgrow every power of `k`. -/
theorem other_case (C : ∀ m, Set (Operation m)) (hC : IsClone C)
    (h₁ : maj ∉ C 3) (h₂ : minority ∉ C 3) :
    (∃ R ∈ Inv C, R.arity ≤ 4 ∧ ¬ CA {R}) ∧
    ∃ b : ℕ, (b = 1 ∨ b = 2) ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts (Inv C) (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := Bridge.other_case_proof C hC h₁ h₂

#print axioms other_case

/-- A step of Corollary 11.7, last sentence, the direction from the operations to the bounds: if `C`
contains `maj` or `x + y + z`, the counts of `Inv C` above each density are sums of boundedly many
powers of two, and they are polynomially many. -/
theorem coclones_of_mem (C : ∀ m, Set (Operation m)) (hC : IsClone C)
    (h : maj ∈ C 3 ∨ minority ∈ C 3) :
    (∀ α : ℝ, 0 < α → ∃ T : ℕ, ∀ k, ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q → IsPowerSum T q) ∧
    ∀ α : ℝ, 0 < α → ∃ K e : ℕ, ∀ k, {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e := by
  have _ := hC
  exact Bridge.coclones_of_mem_proof C h

#print axioms coclones_of_mem

/-- Corollary 11.7, last sentence: the counts of `Inv C` above each density are sums of boundedly many
powers of two, or polynomially many, exactly when `C` contains `maj` or `x + y + z`. -/
theorem coclones (C : ∀ m, Set (Operation m)) (hC : IsClone C) :
    ((maj ∈ C 3 ∨ minority ∈ C 3) ↔ ∀ α : ℝ, 0 < α → ∃ T : ℕ, ∀ k, ∀ q ∈ counts (Inv C) k,
      α * 2^k ≤ q → IsPowerSum T q) ∧
    ((maj ∈ C 3 ∨ minority ∈ C 3) ↔ ∀ α : ℝ, 0 < α → ∃ K e : ℕ, ∀ k,
      {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e) := Bridge.coclones_proof C hC

#print axioms coclones

end FiniteMath.Verification.CubeSectionCoclones
