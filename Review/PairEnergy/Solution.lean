module

public import FiniteMath.ExactWalk.PairEnergySharp
public import FiniteMath.ExactWalk.VolumeWitness
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Rank gained from two independent sign patterns

Take a real matrix C with t rows and columns indexed by a finite set J.
Choose two column bases. Independently draw two bit patterns from the
same law μ and multiply the signs at each coordinate. Use these products
to flip columns of C. Stacking the resulting rows below the original rows
imposes extra linear constraints. The bound measures the expected number
of extra independent constraints using the two bases and the pairwise
sign correlations. The coordinates within a draw may be dependent.
-/

noncomputable section
namespace FiniteMath.Review.PairEnergy

open Finset Matrix
open scoped Classical

variable {J : Type} [finiteJ : Fintype J] {t : ℕ}

/-- Map a bit to a sign, sending zero to -1 and one to +1. -/
def spin (b : ZMod 2) : ℝ := ((2 * (b.val : ℤ) - 1 : ℤ) : ℝ)

/-- The uncentered mean of the product of signs at i and j in one draw.
No assumption on their individual means is imposed. -/
def correlation (μ : (J → ZMod 2) → ℝ) (i j : J) : ℝ :=
  ∑ x : J → ZMod 2, μ x * (spin (x i) * spin (x j))

/-- Column indices appearing in exactly one of the two selections. -/
def difference (u v : Fin t ↪ J) : Finset J :=
  univ.filter fun i => ¬ (i ∈ Set.range u ↔ i ∈ Set.range v)

/-- For a full row rank matrix A this is the orthogonal projector onto
its row space. Every use below has full row rank by the basis hypotheses. -/
def projector (A : Matrix (Fin t) J ℝ) : Matrix J J ℝ :=
  Aᵀ * (A * Aᵀ)⁻¹ * A

/-- Expected rank of the stacked matrix minus t, using the product law μ × μ.
A nonsingular t-column minor of C ensures the original rank is exactly t. -/
def meanGain (C : Matrix (Fin t) J ℝ) (μ : (J → ZMod 2) → ℝ) : ℝ :=
  ∑ x, ∑ y, μ x * μ y *
    (((Matrix.fromRows C
      (C * diagonal (fun i => spin (x i) * spin (y i)))).rank - t : ℕ) : ℝ)

private theorem meanGain_eq (C : Matrix (Fin t) J ℝ) (μ : (J → ZMod 2) → ℝ) :
    meanGain C μ =
      ∑ x, ∑ y, μ x * μ y * (LazyWalk.Exact.extra C (x+y) : ℝ) := by
  unfold meanGain
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hm : diagonal (fun i => spin (x i) * spin (y i)) =
      LazyWalk.Exact.mask (x+y) := by
    unfold LazyWalk.Exact.mask
    apply congrArg Matrix.diagonal
    funext i
    have h : ∀ a b : ZMod 2, LazyWalk.sign a * LazyWalk.sign b = -LazyWalk.sign (a+b) :=
      by decide
    change (LazyWalk.sign (x i) : ℝ) * (LazyWalk.sign (y i) : ℝ) =
      -(LazyWalk.sign (x i + y i) : ℝ)
    exact_mod_cast h (x i) (y i)
  rw [hm]
  rfl

/-- For each positive tolerance below one half, one positive column scaling
puts every diagonal entry indexed by the symmetric difference within that
tolerance of one half. The scaling may depend on the tolerance. -/
theorem approximate_balance (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J)
    (hu : (C.submatrix id u).det ≠ 0) (hv : (C.submatrix id v).det ≠ 0)
    {ε : ℝ} (positive : 0 < ε) (small : ε < 1/2) :
    ∃ w : J → ℝ, (∀ i, 0 < w i) ∧ ∀ i ∈ difference u v,
      1/2 - ε ≤ projector (C * diagonal w) i i ∧
      projector (C * diagonal w) i i ≤ 1/2 + ε := by
  exact LazyWalk.Exact.exists_balanced_tolerance (C := C) (u := u) (v := v)
    hu hv positive small

/-- For every positive column scaling, squared entries of its row projector
weighted by the deficits of squared correlations bound the expected
rank gain from below. The rank gain uses the original matrix C. -/
theorem projection_bound (C : Matrix (Fin t) J ℝ) (u : Fin t ↪ J)
    (hu : (C.submatrix id u).det ≠ 0)
    (μ : (J → ZMod 2) → ℝ) (nonneg : ∀ x, 0 ≤ μ x) (mass : (∑ x, μ x) = 1)
    (w : J → ℝ) (positive : ∀ i, 0 < w i) :
    let P := projector (C * diagonal w)
    (∑ i, ∑ j, (P i j)^2 * (1 - (correlation μ i j)^2)) ≤ meanGain C μ := by
  have hscaled := LazyWalk.Exact.goodBasis_scaled (C := C) (u := u) hu positive
  have hs := LazyWalk.Exact.rowProj_symmetric (C * diagonal w)
  have hp := LazyWalk.Exact.rowProj_idempotent _ hscaled
  have he := LazyWalk.Exact.average_mask_trace_loss hs hp μ mass
  refine le_trans he.symm.le ?_
  rw [meanGain_eq]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left
      (LazyWalk.Exact.trace_scaled_le_extra C w positive hscaled (x+y))
      (mul_nonneg (nonneg x) (nonneg y))

/-- If every off-diagonal correlation has magnitude at most ρ, each
coordinate in the symmetric difference contributes at least (1-ρ²)/4
to the lower bound on the expected rank gain. -/
theorem pair_energy_bound (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J)
    (hu : (C.submatrix id u).det ≠ 0) (hv : (C.submatrix id v).det ≠ 0)
    (μ : (J → ZMod 2) → ℝ) (nonneg : ∀ x, 0 ≤ μ x) (mass : (∑ x, μ x) = 1)
    {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (bound : ∀ i j : J, i ≠ j → |correlation μ i j| ≤ ρ) :
    (1 - ρ^2) * ((difference u v).card : ℝ) / 4 ≤ meanGain C μ := by
  rw [meanGain_eq]
  exact LazyWalk.Exact.pair_energy_sharp C u v μ hu hv nonneg mass lo hi bound

/-- A one-row matrix with two unit columns attains equality for each
signed correlation r from -1 to 1. Each equal-bit pattern gets mass
(1+r)/4 and each unequal pattern gets mass (1-r)/4. Both individual
signs have mean zero and the correlation bound can be taken to be |r|. -/
theorem two_column_equality {r : ℝ} (lo : -1 ≤ r) (hi : r ≤ 1) :
    let C : Matrix (Fin 1) Bool ℝ := Matrix.of fun _i _j => 1
    let u : Fin 1 ↪ Bool := ⟨fun _i => false, fun i j _h => Subsingleton.elim i j⟩
    let v : Fin 1 ↪ Bool := ⟨fun _i => true, fun i j _h => Subsingleton.elim i j⟩
    let μ : (Bool → ZMod 2) → ℝ :=
      fun x => if x false = x true then (1+r)/4 else (1-r)/4
    C.rank = 1 ∧ (C.submatrix id u).det ≠ 0 ∧ (C.submatrix id v).det ≠ 0 ∧
    (difference u v).card = 2 ∧
    (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
    (∀ i, ∑ x, μ x * spin (x i) = 0) ∧
    (∀ i j : Bool, i ≠ j → correlation μ i j = r) ∧
    meanGain C μ = (1 - r^2) * ((difference u v).card : ℝ) / 4 := by
  obtain ⟨hr, hu, hv, hcard, hμ, hmass, hmean, hc, he⟩ :=
    LazyWalk.Exact.pair_energy_witness lo hi
  refine ⟨hr, hu, hv, hcard, hμ, hmass, hmean, hc, ?_⟩
  rw [meanGain_eq]
  have same : (fun a b : Bool => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Bool) := Subsingleton.elim _ _
  rw [same]
  exact he

end FiniteMath.Review.PairEnergy
