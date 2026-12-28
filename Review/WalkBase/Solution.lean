module

public import Review.WalkMoreProof.Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/-!
# The optimal base, its expansion, and equality at p = 0

A is a rational matrix of rank k. M is the probability that A applied to independent
fair signs equals a real target b, and Z the probability that A applied to independent
lazy steps equals zero. The bound is (2α)^k M ≤ Z with α = 1 − 4p + 6p².

At p = 0 it is an equality exactly when every choice of signs off a column basis extends
to a solution. For 0 ≤ p ≤ 1/32 the least base γ valid in M ≤ γ^k Z is 1/(2α), and it
stays the least one if only the target 0, or only one rank k ≥ 1, is allowed.
-/

noncomputable section
namespace FiniteMath.Verification.WalkBase

open Filter Asymptotics
open scoped Classical Topology

/-- A fair bit takes the two residues modulo two with equal probability. -/
abbrev Bit := ZMod 2

/-- A lazy step either stays put or carries one of the two bits. -/
abbrev Step := Option Bit

/-- The two bit values encode the signs −1 and +1. -/
def sign (x : Bit) : ℤ := 2 * (x.val : ℤ) - 1

/-- The displacement is zero for a stay and the encoded sign otherwise. -/
def jump : Step → ℤ
  | none => 0
  | some x => sign x

/-- Each of the two nonzero displacements has probability p. -/
def weight (p : ℝ) : Step → ℝ
  | none => 1 - 2 * p
  | some _ => p

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

variable {I N : Type} [Fintype I]

/-- The signs x solve A x = b. The matrix is rational and the target real. -/
def Solves (A : Matrix N I ℚ) (b : N → ℝ) (x : I → Bit) : Prop :=
  ∀ j, ((∑ i, A j i * sign (x i) : ℚ) : ℝ) = b j

/-- M: probability that independent fair signs solve A x = b. -/
def signMass (A : Matrix N I ℚ) (b : N → ℝ) : ℝ :=
  (Fintype.card {x : I → Bit // Solves A b x} : ℝ) / 2 ^ Fintype.card I

/-- Z: probability that A applied to independent lazy steps equals zero. -/
def lazyMass (p : ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℚ)) = 0 then 1 else 0)

/-! ### Equality at p = 0 -/

/-- The columns indexed by B are a basis of the column space of A. -/
def ColumnBasis (A : Matrix N I ℚ) (B : Finset I) : Prop :=
  LinearIndependent ℚ (fun i : B => A.col i) ∧ ∀ j, A.col j ∈ Submodule.span ℚ (A.col '' B)

/-- Every choice of signs off B extends to a solution of A x = b. -/
def Extends (A : Matrix N I ℚ) (b : N → ℝ) (B : Finset I) : Prop :=
  ∀ x : I → Bit, ∃ y : I → Bit, (∀ i, i ∉ B → y i = x i) ∧ Solves A b y

/-- At p = 0 we have α = 1 and Z = 1. -/
theorem zero_values (A : Matrix N I ℚ) : pairMass 0 = 1 ∧ lazyMass 0 A = 1 := ⟨by norm_num [pairMass], WalkMore.lazy_zero A⟩

/-- The bound at p = 0. -/
theorem zero_bound (A : Matrix N I ℚ) (b : N → ℝ) : signMass A b ≤ (1/2) ^ A.rank := WalkMore.signMass_le_half A b

/-- There is a column basis, and each one has as many columns as the rank. -/
theorem column_basis (A : Matrix N I ℚ) :
    (∃ B, ColumnBasis A B) ∧ ∀ B, ColumnBasis A B → B.card = A.rank := ⟨WalkMore.basis_exists A, fun _ h => WalkMore.basis_card h⟩

private theorem zero_iff (A : Matrix N I ℚ) (b : N → ℝ) :
    (2 * pairMass 0) ^ A.rank * signMass A b = lazyMass 0 A ↔
      Fintype.card {x : I → Bit // Solves A b x} = 2 ^ (Fintype.card I - A.rank) := by
  rw [(zero_values A).1, (zero_values A).2, mul_one]
  exact WalkMore.equality_count A b

/-- Equality at p = 0, tested on any one column basis. -/
theorem zero_equality (A : Matrix N I ℚ) (b : N → ℝ) (B : Finset I) (basis : ColumnBasis A B) :
    (2 * pairMass 0) ^ A.rank * signMass A b = lazyMass 0 A ↔ Extends A b B := (zero_iff A b).trans (WalkMore.extends_iff b basis).symm

/-- Equality at p = 0 means that the number of sign solutions is the largest one
possible, 2^(n−k) for n columns. -/
theorem zero_sections (A : Matrix N I ℚ) (b : N → ℝ) :
    Fintype.card {x : I → Bit // Solves A b x} ≤ 2 ^ (Fintype.card I - A.rank) ∧
    ((2 * pairMass 0) ^ A.rank * signMass A b = lazyMass 0 A ↔
      Fintype.card {x : I → Bit // Solves A b x} = 2 ^ (Fintype.card I - A.rank)) := ⟨WalkMore.solutions_le A b, zero_iff A b⟩

/-! ### The optimal base -/

/-- Each of k independent columns occurs twice. -/
def pairs (k : ℕ) : Matrix (Fin k) (Fin k × Bool) ℚ :=
  Matrix.of fun i j => if i = j.1 then 1 else 0

/-- The example of k pairs: rank k, M = 2^(−k) and Z = α^k, for every real p. -/
theorem pair_values (p : ℝ) (k : ℕ) :
    (pairs k).rank = k ∧ signMass (pairs k) 0 = (1/2)^k ∧
    lazyMass p (pairs k) = pairMass p ^ k := by
  have h : signMass (pairs k) 0 = LazyWalk.signMass (LazyWalk.pairMatrix k) 0 :=
    WalkMore.signMass_zero _
  exact ⟨LazyWalk.pair_rank k, h.trans (LazyWalk.pair_sign_mass k), LazyWalk.pair_lazy_mass p k⟩

/-- The base γ ≥ 0 works for all rational matrices with rank in K and all real targets.
All ranks are K = ℕ, a cutoff is K = {k | k₀ ≤ k}, one rank is K = {k}. -/
def Admits (p γ : ℝ) (K : Set ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℝ),
    A.rank ∈ K → signMass A b ≤ γ ^ A.rank * lazyMass p A

/-- The same with the target zero only. -/
def AdmitsZero (p γ : ℝ) (K : Set ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ),
    A.rank ∈ K → signMass A 0 ≤ γ ^ A.rank * lazyMass p A

/-- Probability that independent fair signs lie in the rational subspace V. -/
def spaceSign (V : Submodule ℚ (I → ℚ)) : ℝ :=
  (Fintype.card {x : I → Bit // (fun i => (sign (x i) : ℚ)) ∈ V} : ℝ) / 2 ^ Fintype.card I

/-- Probability that independent lazy steps lie in V. -/
def spaceLazy (p : ℝ) (V : Submodule ℚ (I → ℚ)) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if (fun i => (jump (y i) : ℚ)) ∈ V then 1 else 0)

/-- The base γ ≥ 0 works for all rational subspaces with codimension in K. -/
def AdmitsSpaces (p γ : ℝ) (K : Set ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I : Type} [Fintype I] (V : Submodule ℚ (I → ℚ)),
    Module.finrank ℚ ((I → ℚ) ⧸ V) ∈ K →
      spaceSign V ≤ γ ^ Module.finrank ℚ ((I → ℚ) ⧸ V) * spaceLazy p V

/-- The optimal base for ranks in K. -/
def optimal (p : ℝ) (K : Set ℕ) : ℝ := sInf {γ : ℝ | Admits p γ K}

variable {p : ℝ} {K : Set ℕ}

/-- The optimal base is attained and equals 1/(2α), for every set of ranks that contains
a positive one. -/
theorem optimal_value (hp : 0 ≤ p) (hle : p ≤ 1/32) (hK : ∃ k ∈ K, 0 < k) :
    IsLeast {γ : ℝ | Admits p γ K} (optimal p K) ∧ optimal p K = 1 / (2 * pairMass p) := by
  have h : IsLeast {γ : ℝ | Admits p γ K} (1 / (2 * pairMass p)) :=
    ⟨WalkMore.base_admits hp hle K, fun _ h => WalkMore.base_least hK (WalkMore.admits_zero h)⟩
  have h' : optimal p K = 1 / (2 * pairMass p) := h.csInf_eq
  exact ⟨by rwa [h'], h'⟩

/-- The same base is the least one when only the target zero is allowed. -/
theorem zero_target (hp : 0 ≤ p) (hle : p ≤ 1/32) (hK : ∃ k ∈ K, 0 < k) :
    IsLeast {γ : ℝ | AdmitsZero p γ K} (optimal p K) := by
  rw [(optimal_value hp hle hK).2]
  exact ⟨WalkMore.admits_zero (WalkMore.base_admits hp hle K), fun _ h => WalkMore.base_least hK h⟩

/-- The same base is the least one for rational subspaces. -/
theorem subspaces (hp : 0 ≤ p) (hle : p ≤ 1/32) (hK : ∃ k ∈ K, 0 < k) :
    IsLeast {γ : ℝ | AdmitsSpaces p γ K} (optimal p K) := by
  rw [(optimal_value hp hle hK).2]
  exact ⟨WalkMore.spaces_iff.mpr (WalkMore.admits_zero (WalkMore.base_admits hp hle K)),
    fun _ h => WalkMore.base_least hK (WalkMore.spaces_iff.mp h)⟩

/-- The error of 1/2 + 2p + 5p², exactly and between two explicit bounds. -/
theorem expansion_error (hp : 0 ≤ p) (hle : p ≤ 1/32) (hK : ∃ k ∈ K, 0 < k) :
    optimal p K - (1/2 + 2*p + 5*p^2) = (8*p^3 - 30*p^4) / pairMass p ∧
    8*p^3 ≤ optimal p K - (1/2 + 2*p + 5*p^2) ∧
    optimal p K - (1/2 + 2*p + 5*p^2) ≤ 8*p^3 + 2*p^4 := by
  rw [(optimal_value hp hle hK).2]
  have h : 1 / (2 * pairMass p) - (1/2 + 2*p + 5*p^2) = (8*p^3 - 30*p^4) / pairMass p :=
    WalkMore.error_exact p
  have h' : 8*p^3 ≤ (8*p^3 - 30*p^4) / pairMass p ∧
    (8*p^3 - 30*p^4) / pairMass p ≤ 8*p^3 + 2*p^4 := WalkMore.error_bounds hp hle
  exact ⟨h, h ▸ h'⟩

/-- The expansion 1/2 + 2p + 5p² + O(p³) as p decreases to zero. The set of ranks may
vary with p. -/
theorem expansion (K : ℝ → Set ℕ) (hK : ∀ p, ∃ k ∈ K p, 0 < k) :
    (fun p => optimal p (K p) - (1/2 + 2*p + 5*p^2)) =O[𝓝[>] 0] (fun p => p^3) := by
  refine IsBigO.of_bound 9 ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/32 by norm_num)] with p hp
  obtain ⟨-, h1, h2⟩ := expansion_error hp.1.le hp.2 (hK p)
  have h3 : 0 ≤ p^3 := by have := hp.1; positivity
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h3]
  nlinarith [mul_nonneg h3 (sub_nonneg.mpr hp.2)]

end FiniteMath.Verification.WalkBase
