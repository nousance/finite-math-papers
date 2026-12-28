module

public import Review.Tikhomirov.Nets.Net
public import Review.Tikhomirov.Nets.OpNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Operator norm of a real matrix from nets (N4, matrix form)

Matrix forms of the lemmas of `Review/Tikhomirov/Nets/OpNorm.lean`, for
Tikhomirov, "Singularity of random Bernoulli matrices". Nothing here is
probabilistic.

## Representation

A real matrix `A : Matrix m n ℝ` (`m`, `n` finite index types, e.g. `Fin m`,
`Fin n`) acts as `Matrix.toEuclideanLin A :
EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m`, that is
`Matrix.toEuclideanLin A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)`
(`toEuclideanLin_apply_eq`), with the Euclidean norms on both sides. The inner
product `⟪A y, z⟫` is `z ⬝ᵥ A *ᵥ y = ∑ i, ∑ j, z i * A i j * y j`
(`inner_toEuclideanLin`, `inner_toEuclideanLin_eq_sum`). The continuous linear
map is `euclideanCLM A`; its operator norm is the `L²` operator norm of `A` of
Mathlib (`Matrix.Norms.L2Operator`), see `l2_opNorm_eq_norm_euclideanCLM`.

"`N` is an `ε`-net of the unit sphere" is the hypothesis
`∀ x, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε` on a set `N`.

## Degenerate dimensions

For `n` empty every `x` is `0` and all statements hold trivially. For `m`
empty and `n` nonempty the two-net statement needs `0 ≤ K` (the net `M` of the
empty sphere may be empty, which makes the hypothesis on `K` vacuous); this
hypothesis is therefore part of the two-net statements. The one-net statement
`matrix_norm_le_of_net` needs no sign hypothesis; its norm form
`norm_euclideanCLM_le_of_net` needs `0 ≤ K` (for `n` empty).
-/

namespace Tikhomirov.Nets

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The continuous linear map `EuclideanSpace ℝ n → EuclideanSpace ℝ m` of a
real matrix. -/
noncomputable def euclideanCLM (A : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

@[simp]
theorem euclideanCLM_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclideanCLM A x = Matrix.toEuclideanLin A x :=
  rfl

omit [Fintype m] in
/-- `Matrix.toEuclideanLin` is `mulVec` between the Euclidean spaces. -/
theorem toEuclideanLin_apply_eq (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) :=
  rfl

/-- The inner product `⟪A y, z⟫` as a dot product. -/
theorem inner_toEuclideanLin (A : Matrix m n ℝ) (y : EuclideanSpace ℝ n)
    (z : EuclideanSpace ℝ m) :
    inner ℝ (Matrix.toEuclideanLin A y) z = WithLp.ofLp z ⬝ᵥ A *ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

/-- The inner product `⟪A y, z⟫` as the bilinear sum `∑ i j, z i * A i j * y j`. -/
theorem inner_toEuclideanLin_eq_sum (A : Matrix m n ℝ) (y : EuclideanSpace ℝ n)
    (z : EuclideanSpace ℝ m) :
    inner ℝ (Matrix.toEuclideanLin A y) z = ∑ i, ∑ j, z i * A i j * y j := by
  rw [inner_toEuclideanLin]
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The `L²` operator norm of a real matrix (Mathlib's
`Matrix.Norms.L2Operator`) is the operator norm of `euclideanCLM A`. -/
theorem l2_opNorm_eq_norm_euclideanCLM (A : Matrix m n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖A‖) = ‖euclideanCLM A‖ :=
  rfl

/-- **Operator norm of a matrix from a net (N4 a).** If `N` is an `ε`-net of
the unit sphere of `EuclideanSpace ℝ n`, `ε < 1`, and `‖A y‖ ≤ K` for `y ∈ N`,
then `‖A x‖ ≤ K / (1 - ε) * ‖x‖` for all `x`. -/
theorem matrix_norm_le_of_net (A : Matrix m n ℝ) {N : Set (EuclideanSpace ℝ n)} {ε K : ℝ}
    (hε : ε < 1) (hN : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hK : ∀ y ∈ N, ‖Matrix.toEuclideanLin A y‖ ≤ K) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ K / (1 - ε) * ‖x‖ :=
  norm_apply_le_of_net (euclideanCLM A) hε hN hK x

/-- N4 a, norm form: `‖A‖ ≤ K / (1 - ε)` for the operator norm of
`euclideanCLM A`, when `0 ≤ K`. -/
theorem norm_euclideanCLM_le_of_net (A : Matrix m n ℝ) {N : Set (EuclideanSpace ℝ n)}
    {ε K : ℝ} (hε : ε < 1)
    (hN : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hK : ∀ y ∈ N, ‖Matrix.toEuclideanLin A y‖ ≤ K) (hK0 : 0 ≤ K) :
    ‖euclideanCLM A‖ ≤ K / (1 - ε) :=
  opNorm_le_of_net (euclideanCLM A) hε hN hK hK0

/-- **Operator norm of a matrix from two nets (N4 b).** If `N`, `M` are
`ε`-nets of the unit spheres of `EuclideanSpace ℝ n` and `EuclideanSpace ℝ m`,
`ε < 1`, `0 ≤ K` and `⟪A y, z⟫ ≤ K` for `y ∈ N`, `z ∈ M`, then
`‖A x‖ ≤ K / (1 - ε) ^ 2 * ‖x‖` for all `x`. -/
theorem matrix_norm_le_of_two_nets (A : Matrix m n ℝ) {N : Set (EuclideanSpace ℝ n)}
    {M : Set (EuclideanSpace ℝ m)} {ε K : ℝ} (hε : ε < 1)
    (hN : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hM : ∀ z : EuclideanSpace ℝ m, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (Matrix.toEuclideanLin A y) w ≤ K)
    (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ K / (1 - ε) ^ 2 * ‖x‖ :=
  norm_apply_le_of_two_nets (euclideanCLM A) hε hN hM hK0 hK x

/-- N4 b, two-sided bilinear form:
`|⟪A x, w⟫| ≤ K / (1 - ε) ^ 2 * ‖x‖ * ‖w‖`. -/
theorem matrix_abs_inner_le_of_two_nets (A : Matrix m n ℝ) {N : Set (EuclideanSpace ℝ n)}
    {M : Set (EuclideanSpace ℝ m)} {ε K : ℝ} (hε : ε < 1)
    (hN : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hM : ∀ z : EuclideanSpace ℝ m, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (Matrix.toEuclideanLin A y) w ≤ K)
    (x : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    |inner ℝ (Matrix.toEuclideanLin A x) w| ≤ K / (1 - ε) ^ 2 * ‖x‖ * ‖w‖ :=
  abs_inner_apply_le_of_two_nets (euclideanCLM A) hε hN hM hK0 hK x w

/-- N4 b, norm form: `‖A‖ ≤ K / (1 - ε) ^ 2` for the operator norm of
`euclideanCLM A`. -/
theorem norm_euclideanCLM_le_of_two_nets (A : Matrix m n ℝ) {N : Set (EuclideanSpace ℝ n)}
    {M : Set (EuclideanSpace ℝ m)} {ε K : ℝ} (hε : ε < 1)
    (hN : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hM : ∀ z : EuclideanSpace ℝ m, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (Matrix.toEuclideanLin A y) w ≤ K) :
    ‖euclideanCLM A‖ ≤ K / (1 - ε) ^ 2 :=
  opNorm_le_of_two_nets (euclideanCLM A) hε hN hM hK0 hK

/-- **The usual `ε = 1/4` statement.** There are finite subsets `N`, `M` of
the unit spheres of `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`
with at most `9 ^ n` and `9 ^ m` elements such that, for every real `m × n`
matrix `A` and every `K ≥ 0`, if `⟪A y, z⟫ ≤ K` for all `y ∈ N`, `z ∈ M`,
then `‖A x‖ ≤ 2 K ‖x‖` for all `x` and `‖A‖ ≤ 2 K`. -/
theorem exists_quarter_nets (m n : ℕ) :
    ∃ (N : Finset (EuclideanSpace ℝ (Fin n))) (M : Finset (EuclideanSpace ℝ (Fin m))),
      (∀ y ∈ N, ‖y‖ = 1) ∧ (∀ z ∈ M, ‖z‖ = 1) ∧ N.card ≤ 9 ^ n ∧ M.card ≤ 9 ^ m ∧
      ∀ (A : Matrix (Fin m) (Fin n) ℝ) (K : ℝ), 0 ≤ K →
        (∀ y ∈ N, ∀ z ∈ M, inner ℝ (Matrix.toEuclideanLin A y) z ≤ K) →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin A x‖ ≤ 2 * K * ‖x‖) ∧
          ‖euclideanCLM A‖ ≤ 2 * K := by
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_sphere_net_fin n (ε := 1 / 4) (by norm_num)
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_sphere_net_fin m (ε := 1 / 4) (by norm_num)
  have e : (1 + 2 / (1 / 4) : ℝ) = 9 := by norm_num
  rw [e] at hN2 hM2
  have hNnet : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      ∃ y ∈ (↑N : Set (EuclideanSpace ℝ (Fin n))), ‖x - y‖ ≤ 1 / 4 := fun x hx =>
    (hN3 x hx).imp fun y hy => ⟨Finset.mem_coe.2 hy.1, hy.2.le⟩
  have hMnet : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ = 1 →
      ∃ w ∈ (↑M : Set (EuclideanSpace ℝ (Fin m))), ‖z - w‖ ≤ 1 / 4 := fun z hz =>
    (hM3 z hz).imp fun w hw => ⟨Finset.mem_coe.2 hw.1, hw.2.le⟩
  refine ⟨N, M, hN1, hM1, by exact_mod_cast hN2, by exact_mod_cast hM2, fun A K hK0 hK => ?_⟩
  have hK' : ∀ y ∈ (↑N : Set (EuclideanSpace ℝ (Fin n))),
      ∀ w ∈ (↑M : Set (EuclideanSpace ℝ (Fin m))), inner ℝ (euclideanCLM A y) w ≤ K :=
    fun y hy w hw => hK y (Finset.mem_coe.1 hy) w (Finset.mem_coe.1 hw)
  exact ⟨fun x => norm_apply_le_two_mul_of_quarter_nets (euclideanCLM A) hNnet hMnet hK0 hK' x,
    opNorm_le_two_mul_of_quarter_nets (euclideanCLM A) hNnet hMnet hK0 hK'⟩

end Tikhomirov.Nets
