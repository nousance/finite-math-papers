module

public import Review.SymmQuadraticLengthProof.Rule
public import Review.SymmQuadraticLengthProof.Sizes
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # Dependence on the length of the relation -/

noncomputable section
namespace FiniteMath.SymmQuadraticLength
open Matrix Finset
open scoped Classical
open FiniteMath.Verification.SymmetricQuadratic (Allowed)

theorem uniform : ∃ C₀ : ℕ, ∀ (K : Type) [Field K] (L : Finset K) (_ : (0:K) ∉ L) (z : K → ℤ)
    (_ : (∑ l ∈ L, z l) = 1) (_ : (∑ l ∈ L, z l • l) = 0) (a : K) (_ : a ∈ L) (n : ℕ) (skew : Bool),
    ∃ A : Matrix (Fin n) (Fin n) K, Allowed L skew A ∧
      A.rank ≤ C₀ * (∑ l ∈ L.erase a, (z l).natAbs)^2 * n.sqrt := by
  refine ⟨3328*4*4, fun K _ L nz z hz hzL a ha n s => ?_⟩
  by_cases hn : n = 0
  · subst n
    exact ⟨0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, by simp⟩
  have hslots := slots nz z hz hzL a ha
  generalize (∑ l ∈ L.erase a, (z l).natAbs) = w at hslots ⊢
  obtain ⟨c, e, hw, hc, hs⟩ := hslots
  have hsqrt : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  let E := Nat.clog 2 (n.sqrt + 1)
  have hE : 1 ≤ E := Nat.clog_pos (by norm_num) (by omega)
  have h1 : n.sqrt + 1 ≤ 2^E := Nat.le_pow_clog (by norm_num) _
  have h2 : 2^E ≤ 4 * n.sqrt := (clog_bound (K := n.sqrt+1) (by omega)).trans (by omega)
  obtain ⟨k, b, d, hP, hb⟩ := sizes (W := w+w) (by omega) (Built L a s (w+w)) (start _ _ _ _)
    (step ha c e hc hs) E hE
  obtain ⟨A, hA, hr⟩ := from_pairs hP
  have nN : n ≤ 2^E*2^E := (Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul h1 h1)
  obtain ⟨B, hB, hsmall⟩ := restrict_order hA nN
  refine ⟨B, hB, (hsmall.trans hr).trans (hb.trans ?_)⟩
  calc 3328*(w+w)^2*2^E ≤ 3328*(w+w)^2*(4*n.sqrt) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

theorem uniform_real : ∃ C₀ : ℝ, ∀ (K : Type) [Field K] (L : Finset K) (_ : (0:K) ∉ L) (z : K → ℤ)
    (_ : (∑ l ∈ L, z l) = 1) (_ : (∑ l ∈ L, z l • l) = 0) (a : K) (_ : a ∈ L) (n : ℕ) (skew : Bool),
    ∃ A : Matrix (Fin n) (Fin n) K, Allowed L skew A ∧
      (A.rank : ℝ) ≤ C₀ * ((∑ l ∈ L.erase a, (z l).natAbs : ℕ) : ℝ)^2 * Real.sqrt n := by
  obtain ⟨C, hC⟩ := uniform
  refine ⟨C, fun K _ L nz z hz hzL a ha n s => ?_⟩
  obtain ⟨A, hA, hr⟩ := hC K L nz z hz hzL a ha n s
  refine ⟨A, hA, ?_⟩
  have h1 : (A.rank : ℝ) ≤ C * ((∑ l ∈ L.erase a, (z l).natAbs : ℕ) : ℝ)^2 * (n.sqrt : ℝ) := by
    exact_mod_cast hr
  exact h1.trans (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity))

end FiniteMath.SymmQuadraticLength
