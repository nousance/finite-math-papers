module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Bits and signs: the bordered matrix has rank one more

Deterministic linear algebra used in
`docs/review-deliverables/2026-12-17/uniform-corank-target/proof.md`, §8,
**Corollary (fair bits)**: "multiply rows and columns of the (n+1) × (n+1)
sign matrix by signs so that the first row and column are all +1 ...
Subtracting the first row from the others leaves a matrix of rank 1 + rank B
with B_{ij} = (1 − m_{ij})/2."

Here `B` is an arbitrary `m × n` matrix over a field `K` in which `2 ≠ 0`
(no hypothesis on its entries is used), and `S` is the `(m+1) × (n+1)` matrix
with first row and first column equal to `1` and
`S (i+1) (j+1) = 1 − 2 B i j`. The theorem is `rank S = rank B + 1`. The
normalisation of a sign matrix to one with first row and column `+1`, and the
statement that the rest stays uniform, are not formalized here.

The proof does not row-reduce. It shows that `x ↦ (−Σ x, x)` maps the right
kernel of `B` isomorphically onto the right kernel of `S` and applies
rank–nullity.
-/

namespace UniformCorank

open Matrix Module

variable {K : Type*} [Field K] {m n : ℕ}

/-- The bordered matrix of proof.md §8, Corollary (fair bits): first row and
first column equal to `1`, and entry `1 − 2 B i j` at `(i+1, j+1)`. If `B`
has entries in `{0, 1}` this is a `±1` matrix with `B i j = (1 − S (i+1) (j+1)) / 2`. -/
def bitsToSigns (B : Matrix (Fin m) (Fin n) K) : Matrix (Fin (m + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    Fin.cases (1 : K) (fun i' => Fin.cases (1 : K) (fun j' => 1 - 2 * B i' j') j) i

@[simp]
theorem bitsToSigns_zero_left (B : Matrix (Fin m) (Fin n) K) (j : Fin (n + 1)) :
    bitsToSigns B 0 j = 1 := rfl

@[simp]
theorem bitsToSigns_zero_right (B : Matrix (Fin m) (Fin n) K) (i : Fin (m + 1)) :
    bitsToSigns B i 0 = 1 := by
  cases i using Fin.cases <;> rfl

@[simp]
theorem bitsToSigns_succ_succ (B : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    bitsToSigns B i.succ j.succ = 1 - 2 * B i j := rfl

/-- The linear map `x ↦ (−Σ_j x_j, x)`, which carries `ker B` onto `ker S`. -/
def borderLift (K : Type*) [Field K] (n : ℕ) : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun x := Fin.cons (-∑ j, x j) x
  map_add' x y := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Finset.sum_add_distrib]; ring
    | succ i => simp
  map_smul' c x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Finset.mul_sum]
    | succ i => simp

theorem borderLift_injective : Function.Injective (borderLift K n) := by
  intro x y h
  have := congrArg Fin.tail h
  simpa [borderLift] using this

/-- Row `0` of `S x`: the sum of all coordinates. -/
theorem border_mulVec_zero (S : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (h0 : ∀ j, S 0 j = 1) (x : Fin (n + 1) → K) :
    (S *ᵥ x) 0 = x 0 + ∑ j : Fin n, x j.succ := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, h0]

/-- Row `i+1` of `S x`, in terms of row `0` and `B (tail x)`. -/
theorem border_mulVec_succ (B : Matrix (Fin m) (Fin n) K)
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (h1 : ∀ i, S i 0 = 1) (h2 : ∀ i j, S i.succ j.succ = 1 - 2 * B i j)
    (x : Fin (n + 1) → K) (i : Fin m) :
    (S *ᵥ x) i.succ = (x 0 + ∑ j : Fin n, x j.succ) - 2 * (B *ᵥ Fin.tail x) i := by
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, h1, h2, one_mul, Fin.tail, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- The right kernel of the bordered matrix is the image of the right kernel
of `B` under `x ↦ (−Σ x, x)`. -/
theorem border_ker_eq_map (h2ne : (2 : K) ≠ 0) (B : Matrix (Fin m) (Fin n) K)
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (h0 : ∀ j, S 0 j = 1) (h1 : ∀ i, S i 0 = 1)
    (h2 : ∀ i j, S i.succ j.succ = 1 - 2 * B i j) :
    LinearMap.ker S.mulVecLin = (LinearMap.ker B.mulVecLin).map (borderLift K n) := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map]
  constructor
  · intro h
    have hz : x 0 + ∑ j : Fin n, x j.succ = 0 := by
      rw [← border_mulVec_zero S h0 x, h]; rfl
    refine ⟨Fin.tail x, ?_, ?_⟩
    · funext i
      have hs := border_mulVec_succ B S h1 h2 x i
      rw [h, hz] at hs
      have : 2 * (B *ᵥ Fin.tail x) i = 0 := by
        have h' : (0 : K) = 0 - 2 * (B *ᵥ Fin.tail x) i := hs
        rw [zero_sub] at h'
        exact neg_eq_zero.mp h'.symm
      exact (mul_eq_zero.mp this).resolve_left h2ne
    · have hx0 : x 0 = -∑ j : Fin n, Fin.tail x j := by
        have : x 0 + ∑ j : Fin n, Fin.tail x j = 0 := hz
        exact eq_neg_of_add_eq_zero_left this
      change Fin.cons (-∑ j, Fin.tail x j) (Fin.tail x) = x
      rw [← hx0]
      exact Fin.cons_self_tail x
  · rintro ⟨y, hy, rfl⟩
    have hz : borderLift K n y 0 + ∑ j : Fin n, borderLift K n y j.succ = 0 := by
      simp [borderLift]
    have ht : Fin.tail (borderLift K n y) = y := by
      simp [borderLift]
    funext i
    cases i using Fin.cases with
    | zero => rw [border_mulVec_zero S h0, hz]; rfl
    | succ i =>
      rw [border_mulVec_succ B S h1 h2, hz, ht, hy]
      simp

/-- **T3, hypothesis form, general field.** Let `2 ≠ 0` in `K`. If `S` has
first row and first column equal to `1` and `S (i+1) (j+1) = 1 − 2 B i j`,
then `rank S = rank B + 1`.

Supports proof.md §8, Corollary (fair bits): "Subtracting the first row from
the others leaves a matrix of rank 1 + rank B with B_{ij} = (1 − m_{ij})/2." -/
theorem rank_border_eq (h2ne : (2 : K) ≠ 0) (B : Matrix (Fin m) (Fin n) K)
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (h0 : ∀ j, S 0 j = 1) (h1 : ∀ i, S i 0 = 1)
    (h2 : ∀ i j, S i.succ j.succ = 1 - 2 * B i j) :
    S.rank = B.rank + 1 := by
  have hS := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hS hB
  have hk : finrank K (LinearMap.ker S.mulVecLin) = finrank K (LinearMap.ker B.mulVecLin) := by
    rw [border_ker_eq_map h2ne B S h0 h1 h2]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (borderLift K n) borderLift_injective
        (LinearMap.ker B.mulVecLin))).symm
  omega

/-- **T3, definition form, general field.** `rank (bitsToSigns B) = rank B + 1`
when `2 ≠ 0`. Supports proof.md §8, Corollary (fair bits). -/
theorem rank_bitsToSigns (h2ne : (2 : K) ≠ 0) (B : Matrix (Fin m) (Fin n) K) :
    (bitsToSigns B).rank = B.rank + 1 :=
  rank_border_eq h2ne B _ (bitsToSigns_zero_left B) (bitsToSigns_zero_right B)
    (bitsToSigns_succ_succ B)

/-- **T3 over ℚ, hypothesis form.** For any `B : Matrix (Fin n) (Fin n) ℚ` and
any `S` with `S 0 j = 1`, `S i 0 = 1`, `S (i+1) (j+1) = 1 − 2 B i j`, one has
`rank S = rank B + 1`. No hypothesis on the entries of `B` is used.

Supports proof.md §8, Corollary (fair bits): "Subtracting the first row from
the others leaves a matrix of rank 1 + rank B". -/
theorem rank_signs_eq_rank_bits_add_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (h0 : ∀ j, S 0 j = 1) (h1 : ∀ i, S i 0 = 1)
    (h2 : ∀ i j, S i.succ j.succ = 1 - 2 * B i j) :
    S.rank = B.rank + 1 :=
  rank_border_eq (by norm_num) B S h0 h1 h2

/-- **T3 over ℚ, corank form.** In the situation of
`rank_signs_eq_rank_bits_add_one`, the corank of the `(n+1) × (n+1)` matrix
`S` equals the corank of the `n × n` matrix `B` (truncated subtraction in
`ℕ`; both ranks are at most the size).

Supports proof.md §8, Corollary (fair bits): "P(corank B_n ≥ k) =
P(corank M_{n+1} ≥ k) exactly" — the deterministic identity behind it, after
the first row and column have been normalised to `+1`. -/
theorem corank_signs_eq_corank_bits {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (h0 : ∀ j, S 0 j = 1) (h1 : ∀ i, S i 0 = 1)
    (h2 : ∀ i j, S i.succ j.succ = 1 - 2 * B i j) :
    (n + 1) - S.rank = n - B.rank := by
  rw [rank_signs_eq_rank_bits_add_one B S h0 h1 h2]
  omega

/-- **T3 over ℚ, definition form.** `rank (bitsToSigns B) = rank B + 1` for
every `B : Matrix (Fin n) (Fin n) ℚ`. Supports proof.md §8, Corollary (fair
bits). -/
theorem rank_bitsToSigns_rat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    (bitsToSigns B).rank = B.rank + 1 :=
  rank_bitsToSigns (by norm_num) B

/-- **T3 over ℚ, definition and corank form.**
`(n + 1) − rank (bitsToSigns B) = n − rank B`. Supports proof.md §8,
Corollary (fair bits). -/
theorem corank_bitsToSigns_rat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    (n + 1) - (bitsToSigns B).rank = n - B.rank := by
  rw [rank_bitsToSigns_rat B]
  omega

end UniformCorank
