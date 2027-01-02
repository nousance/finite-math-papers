module
public import Review.NearFair.RefinedCompressible.HeadRelation
public import Review.NearFair.RefinedCompressible.LowEntropy
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov FiniteMath.NearFair.Analytic
noncomputable section

def IndependentHead {m n : ℕ} (S : Finset (Fin m)) (W : Fin m → Fin n → Bool) : Prop :=
  (LowEntropyFamily (fun j (i : S) => W i j) ∧
    LinearIndependent ℝ (signMatrixRect (fun i : S => W i))) ∧
    HeadRelation (signMatrixRect (fun i : S => W i)) (fun i : {i : Fin m // i ∉ S} => W i)

theorem exists_independentHead_bound :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∀ M : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, M + 2 ≤ n →
        ∀ S : Finset (Fin (n - 1)), S.card < M →
        ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
          prob (bernMat p (Fin (n - 1)) (Fin n)) (IndependentHead S) ≤
            C * (2 : ℝ) ^ (2 ^ M) * ((137 : ℝ) / 500) ^ n := by
  obtain ⟨w, hw, hw1000, hfixed⟩ := exists_headRelation_bound
  refine ⟨w, hw, hw1000, ?_⟩
  intro M
  obtain ⟨C, hC, hc⟩ := hfixed (M + 1)
  refine ⟨C, hC, ?_⟩
  intro n hn S hS p hpw hp1
  have hp0 : 0 ≤ p := by linarith
  have hpone : p ≤ 1 := by linarith
  have hcard : Fintype.card {i : Fin (n - 1) // i ∉ S} = n - 1 - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let H : (S → Fin n → Bool) → Prop := fun U =>
    LowEntropyFamily (fun j i => U i j) ∧ LinearIndependent ℝ (signMatrixRect U)
  let G : (S → Fin n → Bool) → ({i : Fin (n - 1) // i ∉ S} → Fin n → Bool) → Prop :=
    fun U V => HeadRelation (signMatrixRect U) V
  have hG (U : S → Fin n → Bool) (hU : H U) :
      prob (bernMat p {i : Fin (n - 1) // i ∉ S} (Fin n)) (G U) ≤ C * ((103 : ℝ) / 200) ^ n := by
    apply hc n S {i : Fin (n - 1) // i ∉ S}
    · rw [hcard]; omega
    · rw [hcard, Fintype.card_coe]; omega
    · rw [hcard]; omega
    · exact hpw
    · exact hp1
    · exact hU.2
  have hcond := prob_piW_split_condition_le (fun _ : Fin (n - 1) => bernVec p (Fin n))
    (fun _ => isLaw_bernVec hp0 hpone (Fin n)) (fun i => i ∈ S) H G hG
  have hcond' : prob (bernMat p (Fin (n - 1)) (Fin n)) (IndependentHead S) ≤
      (C * ((103 : ℝ) / 200) ^ n) * prob (bernMat p S (Fin n)) H := by
    unfold IndependentHead
    have hi := Subsingleton.elim (Subtype.fintype (fun i : Fin (n - 1) => i ∈ S)) (Finset.Subtype.fintype S)
    rw [hi] at hcond
    simpa only [bernMat, H, G] using hcond
  have hlow : prob (bernMat p S (Fin n)) H ≤
      (2 : ℝ) ^ (2 ^ S.card) * ((531 : ℝ) / 1000) ^ n := by
    calc prob (bernMat p S (Fin n)) H ≤ prob (bernMat p S (Fin n))
          (fun U => LowEntropyFamily (fun j i => U i j)) :=
        prob_mono (isLaw_bernMat hp0 hpone _ _).nonneg (fun _ h => h.1)
      _ = prob (bernMat p (Fin n) S) LowEntropyFamily := Reduction.prob_bernMat_swap p _
      _ ≤ (2 : ℝ) ^ (2 ^ Fintype.card S) * patternRate (max p (1 - p)) ^ n :=
        prob_lowEntropyFamily_le hp0 hpone n
      _ ≤ (2 : ℝ) ^ (2 ^ S.card) * ((531 : ℝ) / 1000) ^ n := by
        rw [Fintype.card_coe]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (patternRate_nonneg (hp0.trans (le_max_left _ _)))
        exact (patternRate_mono (show max p (1 - p) ≤ (501 : ℝ) / 1000 by
          apply max_le <;> linarith)).trans patternRate_third_le
  have hcount : (2 : ℝ) ^ (2 ^ S.card) ≤ (2 : ℝ) ^ (2 ^ M) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide : 0 < 2) hS.le)
  calc prob (bernMat p (Fin (n - 1)) (Fin n)) (IndependentHead S)
      ≤ (C * ((103 : ℝ) / 200) ^ n) * ((2 : ℝ) ^ (2 ^ S.card) * ((531 : ℝ) / 1000) ^ n) :=
        hcond'.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
    _ ≤ (C * ((103 : ℝ) / 200) ^ n) * ((2 : ℝ) ^ (2 ^ M) * ((531 : ℝ) / 1000) ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount (by positivity)) (by positivity)
    _ = C * (2 : ℝ) ^ (2 ^ M) * (((103 : ℝ) / 200) * (531 / 1000)) ^ n := by
      rw [mul_pow]; ring
    _ ≤ C * (2 : ℝ) ^ (2 ^ M) * ((137 : ℝ) / 500) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)

end
end NearFair.RefinedCompressible
