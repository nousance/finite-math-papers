module

public import Review.ExpansionReduceProof.Tail
public import Review.ExpansionReduceProof.Linear

@[expose] public section

/-! # From a concentrated frame to a frame on few rows -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k : ℕ}

theorem normF_nonneg (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ normF S A := Real.sqrt_nonneg _

theorem normF_sq (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) :
    normF S A ^ 2 = ∑ i ∈ S, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem normF_cols (A : Matrix (Fin m) (Fin n) ℝ) : normF univ A ^ 2 = ∑ j, norm₂ (fun i => A i j) ^ 2 := by
  rw [normF_sq, sum_comm]
  exact sum_congr rfl fun j _ => (norm₂_sq _).symm

theorem normF_rows (A : Matrix (Fin m) (Fin n) ℝ) : normF univ A ^ 2 = ∑ i, norm₂ (A i) ^ 2 := by
  rw [normF_sq]
  exact sum_congr rfl fun i _ => (norm₂_sq _).symm

/-- A matrix and its transpose have the same norm bounds. -/
theorem NormLe.transpose {A : Matrix (Fin m) (Fin n) ℝ} {K : ℝ} (h : NormLe A K) (hK : 0 ≤ K) :
    NormLe Aᵀ K := by
  intro u
  by_cases h0 : norm₂ (Aᵀ *ᵥ u) = 0
  · rw [h0]
    exact mul_nonneg hK (norm₂_nonneg _)
  have hp : 0 < norm₂ (Aᵀ *ᵥ u) := lt_of_le_of_ne (norm₂_nonneg _) (Ne.symm h0)
  refine le_of_mul_le_mul_right ?_ hp
  have h1 : norm₂ (Aᵀ *ᵥ u) * norm₂ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ u)) := by
    rw [← sq, norm₂_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact sum_congr rfl fun i _ => sq _
  rw [h1]
  refine (le_abs_self _).trans ((dot_le _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (h _) (norm₂_nonneg u)).trans_eq ?_
  ring

theorem NormLe.scale_nonneg {M : Matrix (Fin m) (Fin n) ℝ} {K : ℝ} (h : NormLe M (K * √n)) :
    0 ≤ K * √n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := (norm₂_nonneg _).trans (h (Pi.single ⟨0, hn⟩ 1))
  have h2 : norm₂ (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 1 := by
    simp [norm₂, Pi.single_apply]
  rwa [h2, mul_one] at h1

/-- Products with a matrix of bounded norm, in the Frobenius norm. -/
theorem normF_mul {M : Matrix (Fin m) (Fin n) ℝ} {K : ℝ} (h : NormLe M K) (hK : 0 ≤ K)
    (P : Matrix (Fin m) (Fin d) ℝ) : normF univ (Pᵀ * M) ≤ K * normF univ P := by
  refine (sq_le_sq₀ (normF_nonneg _ _) (mul_nonneg hK (normF_nonneg _ _))).mp ?_
  rw [mul_pow, normF_rows, normF_cols, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm₂_nonneg _) (le_of_eq_of_le ?_ (h.transpose hK fun i => P i k)) 2
  congr 1
  funext j
  change ∑ i, P i k * M i j = ∑ i, M i j * P i k
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem normF_triangle (P P' : Matrix (Fin m) (Fin n) ℝ) :
    normF univ P' ≤ normF univ P + normF univ (P - P') := by
  have key (A : Matrix (Fin m) (Fin n) ℝ) : normF univ A = norm₂ fun q : Fin m × Fin n => A q.1 q.2 := by
    rw [normF, norm₂, Fintype.sum_prod_type]
  rw [key, key, key]
  have h1 := norm₂_add_le (fun q : Fin m × Fin n => P q.1 q.2) fun q => -(P - P') q.1 q.2
  have h2 : norm₂ (fun q : Fin m × Fin n => -(P - P') q.1 q.2) =
      norm₂ fun q : Fin m × Fin n => (P - P') q.1 q.2 := by simp only [norm₂, neg_sq]
  rw [h2] at h1
  refine le_of_eq_of_le (congrArg _ ?_) h1
  funext q
  simp

/-- A nearby net point has small products as well. -/
theorem near_point {M : Matrix (Fin m) (Fin n) ℝ} {P P' : Matrix (Fin m) (Fin d) ℝ} {τ u K : ℝ}
    (hK : NormLe M (K * √n)) (hP : normF univ (Pᵀ * M) ≤ 2 * τ * K * √n)
    (hu : normF univ (P - P') ≤ u) : normF univ (P'ᵀ * M) ≤ (2 * τ + u) * K * √n := by
  have h0 := hK.scale_nonneg
  have h1 := normF_triangle (Pᵀ * M) (P'ᵀ * M)
  have h2 : normF univ (Pᵀ * M - P'ᵀ * M) ≤ K * √n * u := by
    rw [← Matrix.sub_mul, ← Matrix.transpose_sub]
    exact (normF_mul hK h0 _).trans (mul_le_mul_of_nonneg_left hu h0)
  linarith

/-- A frame in the left kernel that is concentrated on `S` gives a frame on `S`. -/
theorem head_frame {M : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin d) ℝ} (hQ : Qᵀ * Q = 1)
    (hM : Qᵀ * M = 0) {S : Finset (Fin m)} {τ K : ℝ} (hτ : τ < 1/2) (hS : normF Sᶜ Q ≤ τ)
    (hK : NormLe M (K * √n)) :
    d ≤ S.card ∧ (∀ w, √(1 - τ ^ 2) * norm₂ w ≤ √(∑ i ∈ S, (Q *ᵥ w) i ^ 2)) ∧
      ∃ P : Matrix (Fin m) (Fin d) ℝ, Pᵀ * P = 1 ∧ (∀ i ∉ S, P i = 0) ∧
        normF univ (Pᵀ * M) ≤ 2 * normF univ (Qᵀ * Matrix.of fun i j => if i ∈ S then 0 else M i j) ∧
        normF univ (Pᵀ * M) ≤ 2 * τ * K * √n := by
  have hτ0 : 0 ≤ τ := (normF_nonneg _ _).trans hS
  have hK0 := hK.scale_nonneg
  have hτ2 : τ ^ 2 ≤ 1/4 := by nlinarith
  -- the part of `Q` on `S`
  let Q₁ : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i k => if i ∈ S then Q i k else 0
  have hQ₁ (w : Fin d → ℝ) (i : Fin m) : (Q₁ *ᵥ w) i = if i ∈ S then (Q *ᵥ w) i else 0 := by
    by_cases hi : i ∈ S <;> simp [Q₁, Matrix.mulVec, dotProduct, hi]
  have hnorm (w : Fin d → ℝ) : norm₂ (Q₁ *ᵥ w) = √(∑ i ∈ S, (Q *ᵥ w) i ^ 2) := by
    rw [norm₂]
    congr 1
    simp only [hQ₁]
    rw [← sum_subset (subset_univ S)]
    · exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · intro i _ hi
      rw [ite_eq_right hi, zero_pow two_ne_zero]
  have hlow (w : Fin d → ℝ) : √(1 - τ ^ 2) * norm₂ w ≤ norm₂ (Q₁ *ᵥ w) := by
    refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm₂_nonneg _)) (norm₂_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), hnorm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have h1 : ∑ i ∈ S, (Q *ᵥ w) i ^ 2 + ∑ i ∈ Sᶜ, (Q *ᵥ w) i ^ 2 = norm₂ w ^ 2 := by
      rw [sum_add_sum_compl, ← norm₂_sq, frame_norm hQ]
    have h2 : ∑ i ∈ Sᶜ, (Q *ᵥ w) i ^ 2 ≤ τ ^ 2 * norm₂ w ^ 2 := by
      calc ∑ i ∈ Sᶜ, (Q *ᵥ w) i ^ 2 ≤ ∑ i ∈ Sᶜ, (∑ k, Q i k ^ 2) * norm₂ w ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            rw [norm₂_sq]
            exact sum_mul_sq_le_sq_mul_sq univ (Q i) w
        _ = normF Sᶜ Q ^ 2 * norm₂ w ^ 2 := by rw [← sum_mul, normF_sq]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normF_nonneg _ _) hS 2) (sq_nonneg _)
    linarith
  have hhalf (w : Fin d → ℝ) : norm₂ w ≤ 2 * norm₂ (Q₁ *ᵥ w) := by
    have h1 : 1/2 ≤ √(1 - τ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm₂_nonneg w)
    linarith [hlow w]
  have hinj : Function.Injective Q₁.mulVecLin := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    by_contra h0
    have h1 := hhalf w
    rw [show Q₁ *ᵥ w = 0 from hw] at h1
    have h2 := norm₂_pos h0
    simp [norm₂] at h1
    linarith [Real.sqrt_nonneg (∑ i, w i ^ 2), show norm₂ w = √(∑ i, w i ^ 2) from rfl]
  have hdim : finrank ℝ Q₁.mulVecLin.range = d := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin]
  obtain ⟨P, hP, hPm⟩ := exists_frame Q₁.mulVecLin.range hdim.ge
  choose R hR using hPm
  have hR' (w : Fin d → ℝ) : Q₁ *ᵥ R w = P *ᵥ w := hR w
  have hPS : ∀ i ∉ S, P i = 0 := fun i hi => funext fun k => by
    have h1 := congrFun (hR' (Pi.single k 1)) i
    rw [hQ₁, ite_eq_right hi, Matrix.mulVec_single_one] at h1
    exact h1.symm
  have hcard : d ≤ S.card := by
    let L : (Fin d → ℝ) →ₗ[ℝ] (S → ℝ) := (LinearMap.funLeft ℝ ℝ Subtype.val).comp Q₁.mulVecLin
    have hL : Function.Injective L := fun v w hvw => hinj (funext fun i => by
      by_cases hi : i ∈ S
      · exact congrFun hvw ⟨i, hi⟩
      · change (Q₁ *ᵥ v) i = (Q₁ *ᵥ w) i
        rw [hQ₁, hQ₁, ite_eq_right hi, ite_eq_right hi])
    simpa using LinearMap.finrank_le_finrank_of_injective hL
  -- the rows outside `S`
  let M₂ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if i ∈ S then 0 else M i j
  have hsmall : normF univ (Pᵀ * M) ≤ 2 * normF univ (Qᵀ * M₂) := by
    refine (sq_le_sq₀ (normF_nonneg _ _) (mul_nonneg zero_le_two (normF_nonneg _ _))).mp ?_
    rw [mul_pow, normF_cols, normF_cols, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm₂_nonneg _) ?_ 2
    let a : Fin d → ℝ := fun k => (Pᵀ * M) k j
    let b : Fin d → ℝ := fun k => (Qᵀ * M₂) k j
    have hdot (w : Fin d → ℝ) : w ⬝ᵥ a = -(R w ⬝ᵥ b) := by
      have h1 : w ⬝ᵥ a = (P *ᵥ w) ⬝ᵥ fun i => M i j := by
        rw [show a = Pᵀ *ᵥ fun i => M i j from rfl, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h2 : R w ⬝ᵥ b = (Q *ᵥ R w) ⬝ᵥ fun i => M₂ i j := by
        rw [show b = Qᵀ *ᵥ fun i => M₂ i j from rfl, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h3 : (Q *ᵥ R w) ⬝ᵥ (fun i => M i j) = 0 := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
        have : Qᵀ *ᵥ (fun i => M i j) = 0 := funext fun k => congrFun (congrFun hM k) j
        rw [this, dotProduct_zero]
      rw [h1, ← hR' w, h2, eq_neg_iff_add_eq_zero, ← h3]
      simp only [dotProduct, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hQ₁]
      by_cases hi : i ∈ S <;> simp [M₂, hi]
    change norm₂ a ≤ 2 * norm₂ b
    by_cases ha : norm₂ a = 0
    · rw [ha]
      exact mul_nonneg zero_le_two (norm₂_nonneg _)
    have hp : 0 < norm₂ a := lt_of_le_of_ne (norm₂_nonneg _) (Ne.symm ha)
    refine le_of_mul_le_mul_left ?_ hp
    have h1 : norm₂ (R a) ≤ 2 * norm₂ a := by
      refine (hhalf _).trans_eq ?_
      rw [hR', frame_norm hP]
    calc norm₂ a * norm₂ a = a ⬝ᵥ a := by
          rw [← sq, norm₂_sq]
          exact sum_congr rfl fun i _ => sq _
      _ = -(R a ⬝ᵥ b) := hdot a
      _ ≤ |R a ⬝ᵥ b| := neg_le_abs _
      _ ≤ norm₂ (R a) * norm₂ b := dot_le _ _
      _ ≤ 2 * norm₂ a * norm₂ b := mul_le_mul_of_nonneg_right h1 (norm₂_nonneg _)
      _ = _ := by ring
  have hrest : normF univ (Qᵀ * M₂) ≤ τ * (K * √n) := by
    let Q₂ : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i k => if i ∈ S then 0 else Q i k
    have h1 : Qᵀ * M₂ = Q₂ᵀ * M := by
      ext k j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [M₂, Q₂, hi]
    have h2 : normF univ Q₂ = normF Sᶜ Q := by
      rw [normF, normF, ← sum_subset (subset_univ Sᶜ)]
      · congr 1
        refine sum_congr rfl fun i hi => sum_congr rfl fun k _ => ?_
        simp [Q₂, mem_compl.mp hi]
      · intro i _ hi
        simp [Q₂, not_not.mp (mt mem_compl.mpr hi)]
    rw [h1]
    refine (normF_mul hK hK0 _).trans ?_
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_right hS hK0
  refine ⟨hcard, fun w => (hlow w).trans_eq (hnorm w), P, hP, hPS, hsmall, hsmall.trans ?_⟩
  linarith

end FiniteMath.Verification.ExpansionReduceSteps
end
