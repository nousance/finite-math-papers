module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic
public import Review.ExpansionSuppProof.Support

@[expose] public section

/-! # Planes of relations at half the leading mass

A plane of relations is a subspace H of `ℝ^m`. Its normalized mass is `2^(dim H)` times the
fraction of the `2^m` sign vectors that satisfy every relation in H. A coordinate is active
when some relation in H uses it. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppSupport

open Module Finset
open scoped Classical

abbrev Plane (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m d : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def Satisfies (H : Plane m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The fraction of sign vectors that satisfy all relations in H. -/
def mass (H : Plane m) : ℝ :=
  ((univ.filter fun y : Fin m → Bool => Satisfies H fun i => sign (y i)).card : ℝ) / 2 ^ m

def beta (H : Plane m) : ℝ := 2 ^ finrank ℝ H * mass H

def active (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

/-- The largest number of active coordinates. -/
def size (d : ℕ) : ℕ := if d = 1 then 5 else 2 * d + 4

/-- Theorem F, the bound. All real planes are allowed. -/
theorem bound (hd : 1 ≤ d) (H : Plane m) (dim : finrank ℝ H = d) (half : beta H = 1/2) :
    (active H).card ≤ size d := by
  exact FiniteMath.Boundary.Expansion.Supp.support_bound hd dim half

#print axioms bound

/-- Theorem F, the bound is attained as soon as there are enough coordinates. -/
theorem sharp (hd : 1 ≤ d) (hm : size d ≤ m) :
    ∃ H : Plane m, finrank ℝ H = d ∧ beta H = 1/2 ∧ (active H).card = size d := by
  exact FiniteMath.Boundary.Expansion.Supp.extremal_exists hd hm

#print axioms sharp

/-- Theorem F, the number of planes on a given set of `size d` labels. The subtraction is
truncated at zero, so `d - 2` is the number p in the paper. -/
theorem count (hd : 1 ≤ d) (A : Finset (Fin m)) (card : A.card = size d) :
    ∃ L : Finset (Plane m),
      (∀ H, H ∈ L ↔ finrank ℝ H = d ∧ beta H = 1/2 ∧ active H = A) ∧
      (L.card : ℚ) = 2 * (size d).factorial / (3 * (d - 2).factorial) := by
  obtain ⟨L, hc, hL⟩ := FiniteMath.Boundary.Expansion.Supp.extremal_planes hd card
  refine ⟨L, hL, ?_⟩
  rw [eq_div_iff (by positivity)]
  have h : ((3 * (d-2).factorial * L.card : ℕ) : ℚ) = (2 * (FiniteMath.Boundary.Expansion.Supp.size d).factorial : ℕ) :=
    congrArg _ hc
  push_cast at h
  rw [mul_comm]
  exact h

#print axioms count

/-- The extremal planes in eight coordinates with `d = 2`: signed sums over three classes
of sizes 2, 2 and 4 are equal. -/
theorem eight (H : Plane 8) :
    finrank ℝ H = 2 ∧ beta H = 1/2 ∧ active H = univ ↔
      ∃ (f : Fin 8 → Fin 3) (e : Fin 8 → Bool) (l : Fin 3),
        (∀ j, (univ.filter fun i => f i = j).card = if j = l then 4 else 2) ∧
        ∀ x, Satisfies H x ↔
          ∀ j k, ∑ i with f i = j, sign (e i) * x i = ∑ i with f i = k, sign (e i) * x i := by
  exact FiniteMath.Boundary.Expansion.Supp.eight_iff

#print axioms eight

end FiniteMath.Verification.ExpansionSuppSupport
