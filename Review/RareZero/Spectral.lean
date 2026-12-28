module

public import Review.Tikhomirov.Compressible.SpectralNorm

@[expose] public section

/-!
# Spectral norm for independent centered bounded finite entries

The norm event needed by the rare-zero net argument is proved for any
finite mean-zero entry law supported in [-1,1]. The proof generalizes
the existing Bernoulli argument using its quarter-net construction.
No spectral probability estimate is an input to this theorem.
-/

namespace FiniteMath.RareZero

open Finset Tikhomirov Tikhomirov.Compressible

noncomputable section

/-- Product law of independent matrix entries with common finite law `μ`. -/
def matrixLaw {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (ι κ : Type*) [Fintype ι] [Fintype κ] : (ι → κ → Ω) → ℝ :=
  piW (fun _ : ι => piW (fun _ : κ => μ))

/-- The real matrix obtained by applying the entry value map. -/
def valueMatrix {Ω ι κ : Type*} (v : Ω → ℝ) (M : ι → κ → Ω) : Matrix ι κ ℝ :=
  fun i j => v (M i j)

theorem isLaw_matrixLaw {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] : IsLaw (matrixLaw μ ι κ) :=
  IsLaw.pi (fun _ => IsLaw.pi (fun _ => hμ))

/-- A centered bounded entry has Gaussian-type exponential-moment control. -/
theorem mgf_value_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {val : Ω → ℝ}
    (hμ : IsLaw μ) (hmean : ∑ a, μ a * val a = 0) (hbound : ∀ a, |val a| ≤ 1) (c : ℝ) :
    ∑ a, μ a * Real.exp (c * val a) ≤ Real.exp (c ^ 2) := by
  have hpt : ∀ a, μ a * Real.exp (c * val a)
      ≤ c * (μ a * val a) + μ a * Real.exp (c ^ 2) := by
    intro a
    have h2 := exp_le_add_exp_sq (c * val a)
    have hsq : (val a) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hbound a)
    have h3 : Real.exp ((c * val a) ^ 2) ≤ Real.exp (c ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg c) hsq
    calc μ a * Real.exp (c * val a)
        ≤ μ a * (c * val a + Real.exp (c ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hμ.nonneg a)
      _ = c * (μ a * val a) + μ a * Real.exp (c ^ 2) := by ring
  calc ∑ a, μ a * Real.exp (c * val a)
      ≤ ∑ a, (c * (μ a * val a) + μ a * Real.exp (c ^ 2)) :=
        sum_le_sum fun a _ => hpt a
    _ = Real.exp (c ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, hmean, mul_zero, zero_add,
          ← sum_mul, hμ.sum_one, one_mul]

section Product

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exponential moment of a linear form in one row. -/
theorem mgf_row_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {val : Ω → ℝ}
    (hμ : IsLaw μ) (hmean : ∑ a, μ a * val a = 0) (hbound : ∀ a, |val a| ≤ 1) (c : κ → ℝ) :
    ∑ v : κ → Ω, piW (fun _ : κ => μ) v * Real.exp (∑ j, c j * val (v j))
      ≤ Real.exp (∑ j, c j ^ 2) := by
  have h : ∑ v : κ → Ω, piW (fun _ : κ => μ) v * ∏ j, Real.exp (c j * val (v j))
      = ∏ j, ∑ b, μ b * Real.exp (c j * val b) :=
    sum_piW_mul_prod (fun _ : κ => μ) (fun j b => Real.exp (c j * val b))
  calc ∑ v : κ → Ω, piW (fun _ : κ => μ) v * Real.exp (∑ j, c j * val (v j))
      = ∑ v : κ → Ω, piW (fun _ : κ => μ) v * ∏ j, Real.exp (c j * val (v j)) :=
        sum_congr rfl fun v _ => by rw [Real.exp_sum]
    _ = ∏ j, ∑ b, μ b * Real.exp (c j * val b) := h
    _ ≤ ∏ j, Real.exp (c j ^ 2) :=
        prod_le_prod₀
          (fun j _ => sum_nonneg fun b _ =>
            mul_nonneg (hμ.nonneg b) (Real.exp_pos _).le)
          (fun j _ => mgf_value_le hμ hmean hbound (c j))
    _ = Real.exp (∑ j, c j ^ 2) := (Real.exp_sum _ _).symm

/-- Exponential moment of a linear form in independent entries with mean zero
and absolute value at most one: `E exp(∑ c_ij val(M_ij)) ≤ exp(∑ c_ij²)`. -/
theorem mgf_matrix_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {val : Ω → ℝ}
    (hμ : IsLaw μ) (hmean : ∑ a, μ a * val a = 0) (hbound : ∀ a, |val a| ≤ 1) (c : ι → κ → ℝ) :
    ∑ M : ι → κ → Ω, matrixLaw μ ι κ M * Real.exp (∑ i, ∑ j, c i j * val (M i j))
      ≤ Real.exp (∑ i, ∑ j, c i j ^ 2) := by
  have h : ∑ M : ι → κ → Ω, piW (fun _ : ι => piW fun _ : κ => μ) M *
        ∏ i, Real.exp (∑ j, c i j * val (M i j))
      = ∏ i, ∑ v : κ → Ω, piW (fun _ : κ => μ) v * Real.exp (∑ j, c i j * val (v j)) :=
    sum_piW_mul_prod (fun _ : ι => piW fun _ : κ => μ)
      (fun i v => Real.exp (∑ j, c i j * val (v j)))
  calc ∑ M : ι → κ → Ω, matrixLaw μ ι κ M * Real.exp (∑ i, ∑ j, c i j * val (M i j))
      = ∑ M : ι → κ → Ω, piW (fun _ : ι => piW fun _ : κ => μ) M *
          ∏ i, Real.exp (∑ j, c i j * val (M i j)) :=
        sum_congr rfl fun M _ => by
          rw [Real.exp_sum]
          rfl
    _ = ∏ i, ∑ v : κ → Ω, piW (fun _ : κ => μ) v *
          Real.exp (∑ j, c i j * val (v j)) := h
    _ ≤ ∏ i, Real.exp (∑ j, c i j ^ 2) :=
        prod_le_prod₀
          (fun i _ => sum_nonneg fun v _ =>
            mul_nonneg (piW_nonneg (fun _ => hμ.nonneg) v) (Real.exp_pos _).le)
          (fun i _ => mgf_row_le hμ hmean hbound (c i))
    _ = Real.exp (∑ i, ∑ j, c i j ^ 2) := (Real.exp_sum _ _).symm

/-- Chernoff bound for a linear form in independent centered bounded entries:
`P{∑ c_ij val(M_ij) ≥ u} ≤ e^{-u²/4}` when `∑ c_ij² ≤ 1`, `u ≥ 0`. -/
theorem prob_bilinear_ge_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {val : Ω → ℝ}
    (hμ : IsLaw μ) (hmean : ∑ a, μ a * val a = 0) (hbound : ∀ a, |val a| ≤ 1) (c : ι → κ → ℝ)
    (hc : ∑ i, ∑ j, c i j ^ 2 ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    prob (matrixLaw μ ι κ) (fun M => u ≤ ∑ i, ∑ j, c i j * val (M i j))
      ≤ Real.exp (-(u ^ 2 / 4)) := by
  have hlaw := isLaw_matrixLaw hμ ι κ
  have hS : ∀ M : ι → κ → Ω, ∑ i, ∑ j, u / 2 * c i j * val (M i j)
      = u / 2 * ∑ i, ∑ j, c i j * val (M i j) := by
    intro M
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hpt : ∀ M : ι → κ → Ω, ind (u ≤ ∑ i, ∑ j, c i j * val (M i j))
      ≤ Real.exp (-(u ^ 2 / 2)) * Real.exp (∑ i, ∑ j, u / 2 * c i j * val (M i j)) := by
    intro M
    refine ind_le_of_imp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun hM => ?_
    rw [← Real.exp_add, hS]
    refine Real.one_le_exp ?_
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hM)]
  have hsq : ∑ i, ∑ j, (u / 2 * c i j) ^ 2 = u ^ 2 / 4 * ∑ i, ∑ j, c i j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  calc prob (matrixLaw μ ι κ) (fun M => u ≤ ∑ i, ∑ j, c i j * val (M i j))
      ≤ Tikhomirov.expect (matrixLaw μ ι κ) (fun M =>
          Real.exp (-(u ^ 2 / 2)) * Real.exp (∑ i, ∑ j, u / 2 * c i j * val (M i j))) :=
        prob_le_expect hlaw.nonneg hpt
    _ = Real.exp (-(u ^ 2 / 2)) * ∑ M : ι → κ → Ω, matrixLaw μ ι κ M *
          Real.exp (∑ i, ∑ j, u / 2 * c i j * val (M i j)) := by
        unfold Tikhomirov.expect
        rw [mul_sum]
        exact sum_congr rfl fun M _ => by ring
    _ ≤ Real.exp (-(u ^ 2 / 2)) * Real.exp (∑ i, ∑ j, (u / 2 * c i j) ^ 2) :=
        mul_le_mul_of_nonneg_left (mgf_matrix_le hμ hmean hbound fun i j => u / 2 * c i j)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-(u ^ 2 / 4)) := by
        rw [← Real.exp_add, hsq]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ u ^ 2 / 4)]

end Product

theorem sum_sq_eq_one_of_norm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ = 1) :
    ∑ j, y j ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]

/-- For unit vectors `y`, `z`: `P{⟨(B - p 1 1ᵀ) y, z⟩ ≥ K} ≤ e^{-K²/4}`. -/
theorem prob_inner_ge_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {val : Ω → ℝ}
    (hμ : IsLaw μ) (hmean : ∑ a, μ a * val a = 0) (hbound : ∀ a, |val a| ≤ 1) {m n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) :
    prob (matrixLaw μ (Fin m) (Fin n))
        (fun M => K ≤ inner ℝ (Matrix.toEuclideanLin (valueMatrix val M) y) z)
      ≤ Real.exp (-(K ^ 2 / 4)) := by
  have hc : ∑ i, ∑ j, (z i * y j) ^ 2 ≤ 1 := by
    have h : ∑ i, ∑ j, (z i * y j) ^ 2 = (∑ i, z i ^ 2) * ∑ j, y j ^ 2 := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h' : ∑ i, ∑ j, (z i * y j) ^ 2 = 1 := by
      rw [h, sum_sq_eq_one_of_norm y hy, sum_sq_eq_one_of_norm z hz, mul_one]
    exact h'.le
  have h : prob (matrixLaw μ (Fin m) (Fin n))
        (fun M => K ≤ ∑ i, ∑ j, z i * y j * val (M i j))
      ≤ Real.exp (-(K ^ 2 / 4)) :=
    prob_bilinear_ge_le hμ hmean hbound (fun i j => z i * y j) hc hK
  refine le_of_eq_of_le (prob_congr _ fun M => ?_) h
  have hsum : ∑ i, ∑ j, z i * valueMatrix val M i j * y j
      = ∑ i, ∑ j, z i * y j * val (M i j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      have e : valueMatrix val M i j = val (M i j) := rfl
      rw [e]
      ring
  rw [Nets.inner_toEuclideanLin_eq_sum, hsum]

/-- **Norm of an independent centered bounded matrix.** For the `m × n`
value matrix whose entry law has mean zero and absolute value at most one,
and `K ≥ 0`, with probability at least `1 - 9^n 9^m e^{-K²/4}`,
`‖valueMatrix val M x‖₂ ≤ 2 K ‖x‖₂` for all `x`. -/
theorem spectral_event {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {val : Ω → ℝ}
    (hμ : IsLaw μ) (hmean : ∑ a, μ a * val a = 0) (hbound : ∀ a, |val a| ≤ 1) (m n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    1 - (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 / 4)) ≤
      prob (matrixLaw μ (Fin m) (Fin n)) (fun M => ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (valueMatrix val M) x‖ ≤ 2 * K * ‖x‖) := by
  classical
  obtain ⟨N, Mn, hN1, hM1, hNc, hMc, hnet⟩ := Nets.exists_quarter_nets m n
  have hlaw := isLaw_matrixLaw hμ (Fin m) (Fin n)
  have hgood : ∀ M : Fin m → Fin n → Ω,
      ¬(∃ q ∈ N ×ˢ Mn, K ≤ inner ℝ (Matrix.toEuclideanLin (valueMatrix val M) q.1) q.2) →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (valueMatrix val M) x‖ ≤ 2 * K * ‖x‖ := by
    intro M hM
    refine (hnet (valueMatrix val M) K hK fun y hy z hz => ?_).1
    by_contra hcon
    exact hM ⟨(y, z), mem_product.mpr ⟨hy, hz⟩, (not_le.mp hcon).le⟩
  have hbad : prob (matrixLaw μ (Fin m) (Fin n))
        (fun M => ∃ q ∈ N ×ˢ Mn, K ≤ inner ℝ (Matrix.toEuclideanLin (valueMatrix val M) q.1) q.2)
      ≤ (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 / 4)) := by
    have hNc' : (N.card : ℝ) ≤ 9 ^ n := by exact_mod_cast hNc
    have hMc' : (Mn.card : ℝ) ≤ 9 ^ m := by exact_mod_cast hMc
    calc prob (matrixLaw μ (Fin m) (Fin n))
          (fun M => ∃ q ∈ N ×ˢ Mn,
            K ≤ inner ℝ (Matrix.toEuclideanLin (valueMatrix val M) q.1) q.2)
        ≤ ∑ q ∈ N ×ˢ Mn, prob (matrixLaw μ (Fin m) (Fin n))
            (fun M => K ≤ inner ℝ (Matrix.toEuclideanLin (valueMatrix val M) q.1) q.2) :=
          prob_exists_le hlaw.nonneg _ _
      _ ≤ ∑ _q ∈ N ×ˢ Mn, Real.exp (-(K ^ 2 / 4)) :=
          sum_le_sum fun q hq =>
            prob_inner_ge_le hμ hmean hbound hK q.1 q.2 (hN1 _ (mem_product.mp hq).1)
              (hM1 _ (mem_product.mp hq).2)
      _ = (N.card : ℝ) * (Mn.card : ℝ) * Real.exp (-(K ^ 2 / 4)) := by
          rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hNc' hMc' (Nat.cast_nonneg _) (by positivity)) (Real.exp_pos _).le
  have hnot : prob (matrixLaw μ (Fin m) (Fin n))
        (fun M => ¬∃ q ∈ N ×ˢ Mn,
          K ≤ inner ℝ (Matrix.toEuclideanLin (valueMatrix val M) q.1) q.2)
      = 1 - prob (matrixLaw μ (Fin m) (Fin n))
        (fun M => ∃ q ∈ N ×ˢ Mn,
          K ≤ inner ℝ (Matrix.toEuclideanLin (valueMatrix val M) q.1) q.2) :=
    hlaw.prob_not _
  have hmono := prob_mono hlaw.nonneg hgood
  linarith


/-- The free-constant operator-norm failure estimate used by Proposition B_Z. -/
theorem spectral_bad_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {val : Ω → ℝ}
    (hμ : IsLaw μ) (hmean : ∑ a, μ a * val a = 0) (hbound : ∀ a, |val a| ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (m n : ℕ) :
    prob (matrixLaw μ (Fin m) (Fin n))
      (fun M => ¬ ∀ x : Fin n → ℝ,
        l2norm ((valueMatrix val M).mulVec x) ≤ K * Real.sqrt n * l2norm x) ≤
      (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 * n / 16)) := by
  have hs := spectral_event hμ hmean hbound m n
    (K := K / 2 * Real.sqrt n) (by positivity)
  have hlaw := isLaw_matrixLaw hμ (Fin m) (Fin n)
  have he : (K / 2 * Real.sqrt (n : ℝ)) ^ 2 / 4 = K ^ 2 * n / 16 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [he] at hs
  have hmono : prob (matrixLaw μ (Fin m) (Fin n))
      (fun M => ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (valueMatrix val M) x‖ ≤
          2 * (K / 2 * Real.sqrt n) * ‖x‖) ≤
      prob (matrixLaw μ (Fin m) (Fin n))
      (fun M => ∀ x : Fin n → ℝ,
        l2norm ((valueMatrix val M).mulVec x) ≤ K * Real.sqrt n * l2norm x) := by
    refine prob_mono hlaw.nonneg fun M hM x => ?_
    have h := hM (WithLp.toLp 2 x)
    rw [Compressible.l2norm_mulVec_eq, Compressible.l2norm_eq_norm]
    convert h using 1; ring
  rw [hlaw.prob_not]
  linarith

/-- Rounding a kernel vector costs only the norm bound in the centered model. -/
theorem rounded_kernel_norm_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {x y : Fin n → ℝ} {a K : ℝ} (hK : 0 ≤ K)
    (hclose : ∀ i, |y i - a * x i| ≤ 1)
    (hnorm : ∀ z, l2norm (M.mulVec z) ≤ K * Real.sqrt n * l2norm z)
    (hkernel : M.mulVec x = 0) : l2norm (M.mulVec y) ≤ K * n := by
  let d : Fin n → ℝ := fun i => y i - a * x i
  have hy : y = d + a • x := by funext i; dsimp [d]; ring
  have hd : l2norm d ≤ Real.sqrt n := by
    unfold l2norm
    apply Real.sqrt_le_sqrt
    calc ∑ i, d i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).mpr (hclose i)
      _ = (n : ℝ) := by simp
  rw [hy, Matrix.mulVec_add, Matrix.mulVec_smul, hkernel, smul_zero, add_zero]
  have h := (hnorm d).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  simpa only [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] using h

end

end FiniteMath.RareZero
