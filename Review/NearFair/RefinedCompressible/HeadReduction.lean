module

public import Review.NearFair.RefinedCompressible.LowEntropy
public import Review.NearFair.NearSparse.Reduction
public import Review.NearFair.RefinedCompressible.HeadRelation

@[expose] public section

/-! # Actual small-tail kernel vectors produce a finite pattern family -/

namespace NearFair.RefinedCompressible

open Finset Tikhomirov Compressible TailSmallBall NearSparse

noncomputable section

def intervalPatterns {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (s τ : ℝ) : Finset (ι → Bool) :=
  univ.filter fun v => |signSum w v + s| ≤ τ / 2

theorem intervalPatterns_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (s : ℝ) {τ : ℝ} (hτ : 0 < τ) (i : ι) (hi : τ ≤ |w i|) :
    UniqueCoordinate (intervalPatterns w s τ) := by
  classical
  refine ⟨i, ?_⟩
  intro x hx y hy hxy
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hs : signSum w x - signSum w y =
      (signValue (x i) - signValue (y i)) * w i := by
    change (∑ j, signValue (x j) * w j) - (∑ j, signValue (y j) * w j) = _
    rw [← sum_sub_distrib, sum_eq_single i]
    · ring
    · intro j _ hji
      rw [hxy j hji]
      ring
    · simp
  have hdiff : |signSum w x - signSum w y| ≤ τ := by
    have he : (signSum w x + s) - (signSum w y + s) = signSum w x - signSum w y := by ring
    have h := abs_sub (signSum w x + s) (signSum w y + s)
    rw [he] at h
    linarith
  have hxi : x i = y i := by
    by_contra hne
    have he : |signValue (x i) - signValue (y i)| = 2 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [signValue] <;> norm_num
    rw [hs, abs_mul, he] at hdiff
    linarith
  funext j
  by_cases hj : j = i
  · simpa [hj] using hxi
  · exact hxy j hj

theorem large_residual_card_le {n : ℕ} (f : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hf : l2norm f ≤ τ * Real.sqrt (n : ℝ) / 20) :
    ((univ.filter fun j => τ / 2 < |f j|).card : ℝ) ≤ (n : ℝ) / 100 := by
  let B := univ.filter fun j => τ / 2 < |f j|
  have hsum : (∑ j, f j ^ 2) ≤ τ ^ 2 * n / 400 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _ : 0 ≤ l2norm f) hf 2
    have he : l2norm f ^ 2 = ∑ j, f j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    change l2norm f ^ 2 ≤ _ at h
    rw [he] at h
    refine h.trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
  have hpoint : ∀ j ∈ B, τ ^ 2 / 4 ≤ f j ^ 2 := by
    intro j hj
    have h := (mem_filter.mp hj).2
    nlinarith [sq_abs (f j), abs_nonneg (f j)]
  have hsmall : (B.card : ℝ) * (τ ^ 2 / 4) ≤ ∑ j, f j ^ 2 := by
    calc (B.card : ℝ) * (τ ^ 2 / 4) = ∑ _j ∈ B, τ ^ 2 / 4 := by simp
      _ ≤ ∑ j ∈ B, f j ^ 2 := sum_le_sum hpoint
      _ ≤ ∑ j, f j ^ 2 := sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  change (B.card : ℝ) ≤ (n : ℝ) / 100
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hτ)).mp
  nlinarith [hsmall.trans hsum]

theorem signSum_head_tail {m : ℕ} (S : Finset (Fin m)) (y : Fin m → ℝ)
    (v : Fin m → Bool) :
    signSum y v = signSum (fun i : S => y i) (fun i => v i) + signSum (restrictTo Sᶜ y) v := by
  change (∑ i, signValue (v i) * y i) =
    (∑ i : S, signValue (v i) * y i) + ∑ i, signValue (v i) * restrictTo Sᶜ y i
  rw [Finset.sum_coe_sort S (fun i => signValue (v i) * y i)]
  have ht : (∑ i, signValue (v i) * restrictTo Sᶜ y i) =
      ∑ i ∈ Sᶜ, signValue (v i) * y i := by
    simp only [restrictTo, mul_ite, mul_zero]
    rw [← sum_filter]
    congr 1
    ext i
    simp
  change (∑ i, signValue (v i) * y i) = (∑ i ∈ S, signValue (v i) * y i) + _
  rw [ht]
  exact (sum_add_sum_compl S (fun i => signValue (v i) * y i)).symm

/-- No bound on the real shift is required: the full finite pattern family
already contains the interval cut out by the actual tail. -/
theorem kernel_head_lowEntropy {p K τ : ℝ} (hK : 64 ≤ K) (hτ : 0 < τ)
    {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hW : CenteredNormEvent p K (fun j i => W i j))
    (y : Fin m → ℝ) (S : Finset (Fin m)) (hS : S.Nonempty)
    (hhead : ∀ i ∈ S, τ ≤ |y i|)
    (htail : l2norm (restrictTo Sᶜ y) ≤ scaleLambda K * τ)
    (hker : signAction (fun j i => W i j) y = 0) :
    LowEntropyFamily (fun j (i : S) => W i j) := by
  let z := restrictTo Sᶜ y
  let f := centeredAction p (fun j i => W i j) z
  let s := (2 * p - 1) * ∑ i, z i
  have hK0 : 0 < K := by linarith
  have hKl : K * scaleLambda K = 1 / 20 := by unfold scaleLambda; field_simp
  have hf : l2norm f ≤ τ * Real.sqrt (n : ℝ) / 20 := by
    have h := (hW z).trans (mul_le_mul_of_nonneg_left htail (by positivity))
    change l2norm f ≤ _ at h
    have he : K * Real.sqrt (n : ℝ) * (scaleLambda K * τ) = τ * Real.sqrt (n : ℝ) / 20 := by
      calc K * Real.sqrt (n : ℝ) * (scaleLambda K * τ) =
          (K * scaleLambda K) * τ * Real.sqrt (n : ℝ) := by ring
        _ = _ := by rw [hKl]; ring
    exact h.trans_eq he
  have heq (j : Fin n) : signSum (fun i : S => y i) (fun i => W i j) + s = -f j := by
    have hk := congrFun hker j
    change signSum y (fun i => W i j) = 0 at hk
    rw [signSum_head_tail S y] at hk
    dsimp [f, s, centeredAction]
    change signSum (fun i : S => y i) (fun i => W i j) +
      (2 * p - 1) * ∑ i, z i = -(signSum z (fun i => W i j) - (2 * p - 1) * ∑ i, z i)
    dsimp [z] at *
    linarith
  let A := intervalPatterns (fun i : S => y i) s τ
  obtain ⟨i, hi⟩ := hS
  refine ⟨A, intervalPatterns_unique _ s hτ ⟨i, hi⟩ (hhead i hi), ?_⟩
  have hsub : (univ.filter fun j : Fin n => (fun i : S => W i j) ∉ A) ⊆
      univ.filter fun j => τ / 2 < |f j| := by
    intro j hj
    have hnot := (mem_filter.mp hj).2
    have h : τ / 2 < |signSum (fun i : S => y i) (fun i => W i j) + s| := by
      simpa only [A, intervalPatterns, mem_filter, mem_univ, true_and, not_le] using hnot
    rw [heq, abs_neg] at h
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (large_residual_card_le f hτ hf)

theorem kernel_head_relation {τ : ℝ} (hτ : 0 < τ)
    {m n : ℕ} (W : Fin m → Fin n → Bool) (y : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : S.Nonempty) (hhead : ∀ i ∈ S, τ ≤ |y i|)
    (hker : signAction (fun j i => W i j) y = 0) :
    HeadRelation (fun (i : S) j => signValue (W i j))
      (fun (i : {i : Fin m // i ∉ S}) j => W i j) := by
  refine ⟨fun i => y i, fun i => -y i, ?_, ?_⟩
  · intro hz
    obtain ⟨i, hi⟩ := hS
    have he := congrFun hz ⟨i, hi⟩
    have hh := hhead i hi
    change y i = 0 at he
    rw [he, abs_zero] at hh
    linarith
  · intro j
    have hk := congrFun hker j
    change (∑ i, signValue (W i j) * y i) = 0 at hk
    have hp := Fintype.sum_subtype_add_sum_subtype (fun i : Fin m => i ∈ S)
      (fun i => signValue (W i j) * y i)
    rw [hk] at hp
    have hp' : (∑ i : S, signValue (W i j) * y i) +
        (∑ i : {i : Fin m // i ∉ S}, signValue (W i j) * y i) = 0 := by
      convert hp using 1
      congr 1
      apply sum_congr
      · ext i
        simp
      · intro i _
        rfl
    change (∑ i : {i : Fin m // i ∉ S}, -y i * signValue (W i j)) =
      ∑ i : S, y i * signValue (W i j)
    have hleft : (∑ i : {i : Fin m // i ∉ S}, -y i * signValue (W i j)) =
        -(∑ i : {i : Fin m // i ∉ S}, signValue (W i j) * y i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hright : (∑ i : S, y i * signValue (W i j)) =
        ∑ i : S, signValue (W i j) * y i := by
      exact sum_congr rfl fun _ _ => by ring
    rw [hleft, hright]
    linarith only [hp']

end

end NearFair.RefinedCompressible
