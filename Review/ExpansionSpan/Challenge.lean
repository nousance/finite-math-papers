module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Finset Topology
open scoped Classical

/-- Count distinct vertices in the real row span. Each Boolean word represents
one point of the cube, regardless of how many row combinations give it. -/
noncomputable def sectionSize {m n : ℕ} (rows : Fin m → Fin n → ℝ) : ℕ :=
  ((univ : Finset (Fin n → Bool)).filter fun b =>
    (fun j => if b j then (1 : ℝ) else -1) ∈ Submodule.span ℝ (Set.range rows)).card

/-- The ternary sample is indexed by column first and uses letters 0, +1, −1. -/
noncomputable def ternarySection {m n : ℕ} (x : Fin n → Fin m → Fin 3) : ℕ :=
  sectionSize (fun i j => ((![(0 : ℤ), 1, -1] (x j i) : ℤ) : ℝ))

noncomputable def ternaryWeight {m n : ℕ} (ρ δ : ℝ) (x : Fin n → Fin m → Fin 3) : ℝ :=
  ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)

/-- The typical count is twice the number of zero-free rows. The mean includes
an additional contribution from equal and opposite column pairs. -/
theorem ternary_cube_section :
    ∀ T : ℝ, 0 ≤ T →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
        let p := (1-ρ)*(1/2+δ)
        let q := (1-ρ)*(1/2-δ)
        let main := 2 * ((n-1 : ℕ) : ℝ) * (1-ρ)^n +
          2^(n-1) * (n.choose 2 : ℝ) * ((ρ^2+p^2+q^2)^(n-1) + (ρ^2+2*p*q)^(n-1))
        (∑ x : Fin n → Fin (n-1) → Fin 3,
          if ternarySection x ≠ 2 * (univ.filter fun i => ∀ j, x j i ≠ 0).card
          then ternaryWeight ρ δ x else 0) ≤ Real.exp (-(c*n)) ∧
        |(∑ x : Fin n → Fin (n-1) → Fin 3, ternaryWeight ρ δ x * ternarySection x) -
          main| ≤ Real.exp (-(c*n)) := by
  sorry

/-- Each Boolean array has the same weight. With exponentially small error
the typical count is 2(n−1) and its mean is (n−1)(n+2). -/
theorem fair_cube_section :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let S := fun x : Fin (n-1) → Fin n → Bool =>
        sectionSize (fun i j => if x i j then (1 : ℝ) else -1)
      (((univ : Finset (Fin (n-1) → Fin n → Bool)).filter fun x =>
          S x ≠ 2*(n-1)).card : ℝ) / 2^((n-1)*n) ≤ Real.exp (-(c*n)) ∧
      |(∑ x, (S x : ℝ)) / 2^((n-1)*n) - ((n-1 : ℕ) : ℝ) * (n+2)| ≤ Real.exp (-(c*n)) := by
  sorry

/-- The distribution functions converge at every threshold to those of
twice a Poisson variable of mean q. The section means tend to 2q + q² cosh(4s). -/
theorem cube_section_transition {ρ δ : ℕ → ℝ} {y s : ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    let q := Real.exp (-y)
    (∀ t : ℝ, Tendsto (fun n => ∑ x : Fin n → Fin (n-1) → Fin 3,
      if (ternarySection x : ℝ) ≤ t then ternaryWeight (ρ n) (δ n) x else 0) atTop
        (𝓝 (∑' k : ℕ, if 2 * (k : ℝ) ≤ t then Real.exp (-q) * (q^k / (k.factorial : ℝ))
          else 0))) ∧
    Tendsto (fun n => ∑ x : Fin n → Fin (n-1) → Fin 3,
      ternaryWeight (ρ n) (δ n) x * ternarySection x) atTop
        (𝓝 (2 * q + q^2 * Real.cosh (4 * s))) := by
  sorry

end FiniteMath.Boundary.Verification
