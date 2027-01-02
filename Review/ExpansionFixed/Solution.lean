module

public import Review.ExpansionProof.LinkFixed
public import Review.ExpansionProof.Singularity

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Fixed

open Filter Finset Topology
open scoped Classical

/-- Each array is counted once. A false entry denotes zero for bits and minus one for signs. -/
def matrix (bits : Bool) {m n : ℕ} (x : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if x i j then 1 else if bits then 0 else -1

/-- Real rank. Select exact row deficiency with point=true and the upper tail otherwise. -/
def rankMass (bits point : Bool) (m n k : ℕ) : ℝ :=
  (((univ : Finset (Fin m → Fin n → Bool)).filter fun x =>
    if point then (matrix bits x).rank + k = m else (matrix bits x).rank + k ≤ m).card : ℝ) /
      2 ^ (m * n)

def sides (m n : ℕ) : ℝ := if m = n then 2 else 1

/-- Rectangle normalization is exact in finite dimensions, with no restriction on the shape. -/
theorem rectangular_border (point : Bool) (m n k : ℕ) :
    rankMass true point m n k = rankMass false point (m+1) (n+1) k := by
  exact Links.border_rankMass point m n k

#print axioms rectangular_border

/-- The proof for proper rectangles and for square defect at least two
uses only the strict interior of the two-sided theorem. -/
theorem interior_coefficients (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m, k ≤ m → m ≤ n → (2 ≤ k ∨ m < n) → ∀ point : Bool,
      |rankMass false point m n k - sides m n *
        ((2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ) * (1/2:ℝ)^(k*n))| ≤ γ^n ∧
      |rankMass true point m n k - sides m n *
        (Nat.stirlingSecond (m+1) (m+1-k) : ℝ) * (1/2:ℝ)^(k*n)| ≤ γ^n := by
  exact Links.fixed_interior k hk

#print axioms interior_coefficients

/-- One error base and one dimension threshold for both laws, both rank
events, and all shapes. The square defect-one case uses the square gap. -/
theorem uniform_coefficients (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m, k ≤ m → m ≤ n → ∀ point : Bool,
      |rankMass false point m n k - sides m n *
        ((2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ) * (1/2:ℝ)^(k*n))| ≤ γ^n ∧
      |rankMass true point m n k - sides m n *
        (Nat.stirlingSecond (m+1) (m+1-k) : ℝ) * (1/2:ℝ)^(k*n)| ≤ γ^n := by
  have h := Links.fixed_bounds true (fun _ => square_gap) k hk
  simp only [true_or, forall_const] at h
  exact h

#print axioms uniform_coefficients

end FiniteMath.Boundary.Verification.Fixed
end
