module

public import Review.BallsBalanceProof.Phase
public import Review.BallsRectangleProof.Rect
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! The two alphabets: covariance matrices, determinants and the Gaussian term. -/

noncomputable section
namespace BallsBalance
open Finset MeasureTheory Matrix
open scoped Real Classical
open BallsRect (A Q card_A card_Q sum_A)

variable {r : ℕ} {L : Finset (Fin r → ℕ)}

/-- The covariance matrix of a uniform letter. -/
def cov (L : Finset (Fin r → ℕ)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a b => (∑ x ∈ L, (x a : ℝ) * x b) / #L - (∑ x ∈ L, (x a : ℝ)) / #L * ((∑ x ∈ L, (x b : ℝ)) / #L)

theorem cov_quad (h : Good L) (θ : Fin r → ℝ) : q L θ = θ ⬝ᵥ cov L *ᵥ θ := by
  have m0 := h.card_pos
  have e1 : θ ⬝ᵥ cov L *ᵥ θ = (∑ x ∈ L, dotp θ x ^ 2) / #L - ((∑ x ∈ L, dotp θ x) / #L) ^ 2 := by
    have a1 : ∑ x ∈ L, dotp θ x ^ 2 = ∑ a, ∑ b, θ a * θ b * ∑ x ∈ L, (x a : ℝ) * x b := by
      simp_rw [mul_sum]
      rw [sum_congr rfl fun x _ => show dotp θ x ^ 2 = ∑ a, ∑ b, θ a * θ b * ((x a : ℝ) * x b) by
        unfold dotp; rw [sq, sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring]
      rw [sum_comm]; refine sum_congr rfl fun a _ => ?_; rw [sum_comm]
    have a2 : ∑ x ∈ L, dotp θ x = ∑ a, θ a * ∑ x ∈ L, (x a : ℝ) := by
      unfold dotp; rw [sum_comm]; exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
    rw [a1, a2]
    have a3 : ((∑ a, θ a * ∑ x ∈ L, (x a : ℝ)) / #L) ^ 2 =
        ∑ a, ∑ b, θ a * θ b * ((∑ x ∈ L, (x a : ℝ)) / #L * ((∑ x ∈ L, (x b : ℝ)) / #L)) := by
      rw [div_pow, sq, sum_mul_sum, sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_div]
      exact sum_congr rfl fun b _ => by field_simp
    rw [a3, sum_div, ← sum_sub_distrib]
    simp only [dotProduct, mulVec, cov, of_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div (univ : Finset (Fin r)), ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [e1]
  have e2 : ∑ x ∈ L, ∑ y ∈ L, (dotp θ x - dotp θ y) ^ 2 =
      2 * #L * ∑ x ∈ L, dotp θ x ^ 2 - 2 * (∑ x ∈ L, dotp θ x) ^ 2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : ∑ x ∈ L, ∑ y ∈ L, 2 * dotp θ x * dotp θ y = 2 * (∑ x ∈ L, dotp θ x) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this, ← mul_sum]; ring
  unfold q; rw [e2]; field_simp

theorem Good.first (h : Good L) (B : Matrix (Fin r) (Fin r) ℝ) (hB : cov L = Bᵀ * B) (d : 0 < (cov L).det) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |In L n / ((2 * π * n) ^ (-(r : ℝ) / 2) * (cov L).det ^ (-(1 : ℝ) / 2)) - 1| ≤ C / n := by
  obtain ⟨C, C0, main⟩ := h.gauss
  have db : (cov L).det = B.det ^ 2 := by rw [hB, det_mul, det_transpose, sq]
  have b0 : B.det ≠ 0 := by rintro e; rw [db, e] at d; norm_num at d
  have rt : (cov L).det ^ (-(1 : ℝ) / 2) = |B.det|⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg d.le, ← Real.sqrt_eq_rpow, db, Real.sqrt_sq_eq_abs]
  have quad : ∀ θ : Fin r → ℝ, q L θ = nrm (B *ᵥ θ) := by
    intro θ
    rw [cov_quad h, hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    unfold nrm dotProduct; exact sum_congr rfl fun _ _ => (sq _).symm
  refine ⟨C * √(2 * π) ^ r * |B.det|, by positivity, fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have pw : (2 * π * n) ^ (-(r : ℝ) / 2) = (√(2 * π) ^ r)⁻¹ * ((√(n : ℝ))⁻¹) ^ r := by
    rw [show -(r : ℝ) / 2 = -(1 / 2 * r) by ring, Real.rpow_neg (by positivity), Real.rpow_mul (by positivity),
      ← Real.sqrt_eq_rpow, Real.rpow_natCast, Real.sqrt_mul (by positivity), mul_pow, mul_inv, inv_pow (√(n : ℝ))]
  have val : ((2 * π) ^ r)⁻¹ * ∫ θ : Fin r → ℝ, Real.exp (-(n / 2 * q L θ)) =
      (2 * π * n) ^ (-(r : ℝ) / 2) * (cov L).det ^ (-(1 : ℝ) / 2) := by
    simp_rw [quad]
    rw [gauss_matrix B b0, rt, pw]
    have e1 : √(π / (n / 2)) = √(2 * π) * (√(n : ℝ))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have e2 : ((2 * π) ^ r : ℝ) = √(2 * π) ^ r * √(2 * π) ^ r := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    rw [e1, e2, mul_pow]
    have : √(2 * π) ^ r ≠ 0 := by positivity
    field_simp
  set G := (2 * π * n) ^ (-(r : ℝ) / 2) * (cov L).det ^ (-(1 : ℝ) / 2) with hG
  have G0 : 0 < G := by rw [hG]; positivity
  have m := main n hn
  rw [val] at m
  rw [div_sub_one G0.ne', abs_div, abs_of_pos G0, div_le_iff₀ G0]
  refine m.trans (le_of_eq ?_)
  rw [hG, pw, rt]
  have : |B.det| ≠ 0 := abs_ne_zero.mpr b0
  have : √(2 * π) ^ r ≠ 0 := by positivity
  field_simp

theorem good_A (r : ℕ) : Good (A r) :=
  ⟨mem_insert_self _ _, fun a => mem_insert_of_mem (mem_image_of_mem _ (mem_univ a))⟩

theorem good_Q (r : ℕ) : Good (Q r) :=
  ⟨by simp [Q], fun a => by
    simp only [Q, Fintype.mem_piFinset]; intro b; by_cases h : b = a
    · subst h; simp
    · simp [h]⟩

/-- The all-ones matrix. -/
def ones (r : ℕ) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ => 1

theorem ones_sq (r : ℕ) : ones r * ones r = (r : ℝ) • ones r := by
  ext a b; simp [ones, Matrix.mul_apply]

theorem cov_A (r : ℕ) : cov (A r) = (1 / ((r : ℝ) + 1)) • (1 : Matrix (Fin r) (Fin r) ℝ) - (1 / ((r : ℝ) + 1) ^ 2) • ones r := by
  have s1 : ∀ a : Fin r, ∑ x ∈ A r, (x a : ℝ) = 1 := by
    intro a; rw [sum_A (fun x => (x a : ℝ))]; simp [Pi.single_apply]
  ext a b
  have s2 : ∑ x ∈ A r, (x a : ℝ) * x b = if a = b then 1 else 0 := by
    rw [sum_A (fun x => (x a : ℝ) * x b)]
    by_cases h : a = b
    · subst h; simp [Pi.single_apply]
    · rw [if_neg h]; simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : a = i
      · subst hi; simp [Pi.single_apply, Ne.symm h]
      · simp [Pi.single_apply, hi]
  simp only [cov, of_apply, s1, s2, card_A, Matrix.sub_apply, Matrix.smul_apply, ones, Matrix.one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> field_simp <;> ring

theorem det_A (r : ℕ) : (cov (A r)).det = 1 / ((r : ℝ) + 1) ^ (r + 1) := by
  have r0 : (r : ℝ) + 1 ≠ 0 := by positivity
  have e : cov (A r) = (1 / ((r : ℝ) + 1)) • (1 + replicateCol Unit (fun _ : Fin r => -(1 / ((r : ℝ) + 1))) *
      replicateRow Unit (fun _ : Fin r => (1 : ℝ))) := by
    rw [cov_A]; ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, ones, of_apply, Matrix.mul_apply,
      replicateCol_apply, replicateRow_apply, smul_eq_mul, univ_unique, sum_singleton]
    field_simp; ring
  rw [e, det_smul, det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  simp only [dotProduct, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [pow_succ, div_pow, one_pow]; field_simp; ring

theorem root_A (r : ℕ) : ∃ B : Matrix (Fin r) (Fin r) ℝ, cov (A r) = Bᵀ * B := by
  set s := √((r : ℝ) + 1) with hs
  have s2 : s ^ 2 = r + 1 := Real.sq_sqrt (by positivity)
  have s0 : 0 < s := by positivity
  set k := 1 / (s * (s + 1)) with hk
  refine ⟨s⁻¹ • (1 - k • ones r), ?_⟩
  have t : (ones r)ᵀ = ones r := rfl
  rw [transpose_smul, transpose_sub, transpose_one, transpose_smul, t, cov_A, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, ones_sq]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, ones, of_apply, smul_eq_mul, mul_one]
  have rr : (r : ℝ) = s ^ 2 - 1 := by linarith
  rw [show (r : ℝ) + 1 = s ^ 2 from s2.symm, rr, hk]
  field_simp; ring

theorem cube_sum (r : ℕ) (f : Fin r → ℕ → ℝ) : ∑ x ∈ Q r, ∏ c, f c (x c) = ∏ c, (f c 0 + f c 1) := by
  unfold Q; rw [← prod_univ_sum]; exact prod_congr rfl fun c _ => by simp

theorem cov_Q (r : ℕ) : cov (Q r) = (1 / 4 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have s1 : ∀ a : Fin r, ∑ x ∈ Q r, (x a : ℝ) = 2 ^ r * (1 / 2) := by
    intro a
    have h := cube_sum r (fun c u => if c = a then (u : ℝ) else 1)
    have e : ∀ x : Fin r → ℕ, ∏ c, (if c = a then (x c : ℝ) else 1) = x a := fun x => by
      rw [prod_ite_eq' univ a (fun c => (x c : ℝ))]; simp
    simp_rw [e] at h
    rw [h]
    have g : ∀ c : Fin r, ((if c = a then ((0 : ℕ) : ℝ) else 1) + if c = a then ((1 : ℕ) : ℝ) else 1) =
        2 * if c = a then 1 / 2 else 1 := fun c => by split_ifs <;> norm_num
    simp_rw [g]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq' univ a (fun _ => (1 / 2 : ℝ))]; simp
  ext a b
  have s2 : ∑ x ∈ Q r, (x a : ℝ) * x b = if a = b then 2 ^ r * (1 / 2) else 2 ^ r * (1 / 4) := by
    split_ifs with hab
    · subst hab
      rw [← s1 a]
      refine sum_congr rfl fun x hx => ?_
      have := Fintype.mem_piFinset.mp hx a
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h <;> simp [h]
    · have h := cube_sum r (fun c u => (if c = a then (u : ℝ) else 1) * if c = b then (u : ℝ) else 1)
      have e : ∀ x : Fin r → ℕ, ∏ c, ((if c = a then (x c : ℝ) else 1) * if c = b then (x c : ℝ) else 1) = x a * x b := fun x => by
        rw [prod_mul_distrib, prod_ite_eq' univ a (fun c => (x c : ℝ)), prod_ite_eq' univ b (fun c => (x c : ℝ))]; simp
      simp_rw [e] at h
      rw [h]
      have g : ∀ c : Fin r, (((if c = a then ((0 : ℕ) : ℝ) else 1) * if c = b then ((0 : ℕ) : ℝ) else 1) +
          (if c = a then ((1 : ℕ) : ℝ) else 1) * if c = b then ((1 : ℕ) : ℝ) else 1) =
          2 * ((if c = a then 1 / 2 else 1) * if c = b then 1 / 2 else 1) := fun c => by
        by_cases h1 : c = a
        · have : c ≠ b := fun h2 => hab (h1.symm.trans h2)
          simp [h1, this, hab]
        · simp only [h1, if_false]; split_ifs <;> norm_num
      simp_rw [g]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_mul_distrib,
        prod_ite_eq' univ a (fun _ => (1 / 2 : ℝ)), prod_ite_eq' univ b (fun _ => (1 / 2 : ℝ))]
      simp; norm_num
  simp only [cov, of_apply, s1, s2, card_Q, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> field_simp <;> norm_num

theorem det_Q (r : ℕ) : (cov (Q r)).det = 1 / 4 ^ r := by
  rw [cov_Q, det_smul, det_one, Fintype.card_fin, mul_one, div_pow, one_pow]

theorem root_Q (r : ℕ) : ∃ B : Matrix (Fin r) (Fin r) ℝ, cov (Q r) = Bᵀ * B := by
  refine ⟨(1 / 2 : ℝ) • 1, ?_⟩
  rw [cov_Q, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  norm_num

/-- Both alphabets at once. -/
theorem both (r : ℕ) {L : Finset (Fin r → ℕ)} (hL : L = A r ∨ L = Q r) :
    Good L ∧ 0 < (cov L).det ∧ ∃ B : Matrix (Fin r) (Fin r) ℝ, cov L = Bᵀ * B := by
  rcases hL with rfl | rfl
  · exact ⟨good_A r, by rw [det_A]; positivity, root_A r⟩
  · exact ⟨good_Q r, by rw [det_Q]; positivity, root_Q r⟩

end BallsBalance
