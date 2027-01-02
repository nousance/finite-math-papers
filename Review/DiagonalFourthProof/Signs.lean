module

public import Review.DiagonalFourthProof.Pairing
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-! # The orientations of the pairs

For fixed pairs the quadratic form is a form in independent signs. The Hanson-Wright inequality is a hypothesis. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset
open scoped Classical Matrix.Norms.L2Operator Matrix

/-- The sign of a bit. -/
def sg (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for fair signs (Rudelson and Vershynin, Theorem 1.1). -/
def HansonWright : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sg (ε i) * B i j * sg (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- The same for any finite index set, with upper bounds for the two norms. -/
lemma hanson {c : ℝ} (c0 : 0 < c) (h : ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
      (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sg (ε i) * B i j * sg (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
        2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖)))
    {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ ι ℝ) {f p u : ℝ} (f0 : 0 ≤ f) (p0 : 0 ≤ p) (u0 : 0 ≤ u)
    (hf : ∑ i, ∑ j, (∑ k, M k i * M k j) ^ 2 ≤ f) (hp : ∀ x : ι → ℝ, ∑ k, (∑ i, M k i * x i) ^ 2 ≤ p * ∑ i, x i ^ 2) :
    (#{ε : ι → Bool | Real.sqrt (u / c * f) + u / c * p < |∑ k, (∑ i, M k i * sg (ε i)) ^ 2 - ∑ k, ∑ i, M k i ^ 2|} : ℝ) ≤
      2 * Real.exp (-u) * Fintype.card (ι → Bool) := by
  set N := Fintype.card ι with hN
  let a : ι ≃ Fin N := Fintype.equivFin ι
  let M' : Matrix κ (Fin N) ℝ := Matrix.of fun k i => M k (a.symm i)
  let B : Matrix (Fin N) (Fin N) ℝ := M'.conjTranspose * M'
  have Bij : ∀ i j, B i j = ∑ k, M k (a.symm i) * M k (a.symm j) := by
    intro i j; change (M'.conjTranspose * M') i j = _; rw [Matrix.mul_apply]; rfl
  set t := Real.sqrt (u / c * f) + u / c * p with ht
  have t0 : 0 ≤ t := by positivity
  have e1 : ∀ ε : Fin N → Bool, ∑ i, ∑ j, sg (ε i) * B i j * sg (ε j) - ∑ i, B i i =
      ∑ k, (∑ i, M k i * sg (ε (a i))) ^ 2 - ∑ k, ∑ i, M k i ^ 2 := by
    intro ε
    congr 1
    · have : ∀ k, (∑ i, M k i * sg (ε (a i))) ^ 2 = ∑ i, ∑ j, sg (ε i) * (M k (a.symm i) * M k (a.symm j)) * sg (ε j) := by
        intro k
        rw [← Equiv.sum_comp a.symm fun i => M k i * sg (ε (a i)), pow_two, sum_mul]
        simp only [Equiv.apply_symm_apply, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      simp only [this, Bij, mul_sum, sum_mul]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    · simp only [Bij]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by
        rw [← Equiv.sum_comp a.symm fun i => M k i ^ 2]; exact sum_congr rfl fun i _ => by ring
  have cardN : (Fintype.card (ι → Bool) : ℝ) = 2 ^ N := by rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
  have cnt : #{ε : ι → Bool | t < |∑ k, (∑ i, M k i * sg (ε i)) ^ 2 - ∑ k, ∑ i, M k i ^ 2|} =
      #{ε : Fin N → Bool | t < |∑ i, ∑ j, sg (ε i) * B i j * sg (ε j) - ∑ i, B i i|} := by
    symm
    apply card_bij (fun ε _ => fun i => ε (a i))
    · intro ε hε
      rw [mem_filter] at hε ⊢
      rw [e1] at hε; exact ⟨mem_univ _, hε.2⟩
    · intro ε _ ε' _ h; funext i
      have := congr_fun h (a.symm i); simpa using this
    · intro ε hε
      refine ⟨fun i => ε (a.symm i), ?_, by funext i; simp⟩
      rw [mem_filter] at hε ⊢
      have e : (fun i => ε (a.symm (a i))) = ε := funext fun i => congrArg ε (a.symm_apply_apply i)
      refine ⟨mem_univ _, ?_⟩
      rw [e1]
      change t < |∑ k, (∑ i, M k i * sg ((fun i => ε (a.symm (a i))) i)) ^ 2 - ∑ k, ∑ i, M k i ^ 2|
      rw [e]; exact hε.2
  rw [cnt, cardN]
  have F : ∑ i, ∑ j, B i j ^ 2 ≤ f := by
    refine le_trans (le_of_eq ?_) hf
    rw [← Equiv.sum_comp a.symm fun i => ∑ j, (∑ k, M k i * M k j) ^ 2]
    apply sum_congr rfl; intro i _
    rw [← Equiv.sum_comp a.symm fun j => (∑ k, M k (a.symm i) * M k j) ^ 2]
    exact sum_congr rfl fun j _ => by rw [Bij]
  have O : ‖B‖ ≤ p := by
    have m : ‖M'‖ ≤ Real.sqrt p := by
      rw [Matrix.l2_opNorm_def]
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt p0, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have := hp fun i => x (a i)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · apply sum_congr rfl; intro k _
        rw [← Equiv.sum_comp a.symm fun i => M k i * x (a i)]
        simp only [Equiv.apply_symm_apply]; rfl
      · rw [Equiv.sum_comp a fun i => x i ^ 2]
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    calc _ ≤ Real.sqrt p * Real.sqrt p := mul_le_mul m m (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = p := Real.mul_self_sqrt p0
  by_cases B0 : B = 0
  · have : #{ε : Fin N → Bool | t < |∑ i, ∑ j, sg (ε i) * B i j * sg (ε j) - ∑ i, B i i|} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro ε _; rw [B0]; simpa using t0
    rw [this]; push_cast; positivity
  have F0 : 0 < ∑ i, ∑ j, B i j ^ 2 := by
    by_contra c
    apply B0
    have z : ∑ i, ∑ j, B i j ^ 2 = 0 := le_antisymm (not_lt.1 c) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ext i j
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg (B i j)).1 z i (mem_univ _)
    have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (B i j)).1 this j (mem_univ _)
    simpa using this
  have O0 : 0 < ‖B‖ := norm_pos_iff.2 B0
  have := h N B t t0
  rw [div_le_iff₀ (by positivity)] at this
  refine this.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  have uc : u / c ≤ min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖) := by
    have s0 := Real.sqrt_nonneg (u / c * f)
    have q0 : 0 ≤ u / c := by positivity
    apply le_min
    · rw [le_div_iff₀ F0]
      calc _ ≤ u / c * f := mul_le_mul_of_nonneg_left F q0
        _ = Real.sqrt (u / c * f) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ t ^ 2 := pow_le_pow_left₀ s0 (by rw [ht]; linarith [mul_nonneg q0 p0]) 2
    · rw [le_div_iff₀ O0]
      calc _ ≤ u / c * p := mul_le_mul_of_nonneg_left O q0
        _ ≤ t := by rw [ht]; linarith
  have := mul_le_mul_of_nonneg_left uc c0.le
  rw [mul_div_cancel₀ _ c0.ne'] at this
  linarith

end DiagonalFourth
