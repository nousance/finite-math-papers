module
public import Review.NearFair.RefinedCompressible.SmallBall
public import Review.NearFair.Analytic.Circuits
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov Compressible TailSmallBall FiniteMath.NearFair.Analytic
noncomputable section

theorem balanced_pattern_mass_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) {k : ℕ} (hk : 0 < k) (σ : Fin k → Bool) :
    columnMass p (fun v : Fin k → Bool => signSum (fun i => copySign (σ i)) v = 0) ≤
      (k.choose (k / 2) : ℝ) * h ^ k := by
  have hsmall : signLevy p (fun i => copySign (σ i)) 0 ≤ (k.choose (k / 2) : ℝ) * h ^ k := by
    have hn : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
    have hs := signLevy_le_choose hp0 hp1 hph hqh (fun i => copySign (σ i)) univ hn
      (t := 0) (fun i _ => by cases σ i <;> norm_num [copySign])
    simpa using hs
  refine LE.le.trans ?_ hsmall
  have he : (fun v : Fin k → Bool => signSum (fun i => copySign (σ i)) v = 0) =
      (fun v => |signSum (fun i => copySign (σ i)) v - 0| ≤ 0) := by
    funext v
    simp
  rw [columnMass, he]
  exact prob_le_levy _ _ _ 0

theorem prob_balancedCircuitOn_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) {k m n : ℕ} (hk : 0 < k)
    (e : Fin k ↪ Fin m) (σ : Fin k → Bool) :
    prob (bernMat p (Fin m) (Fin n)) (BalancedCircuitOn e σ) ≤
      ((k.choose (k / 2) : ℝ) * h ^ k) ^ n := by
  let P := fun v : Fin k → Bool => signSum (fun i => copySign (σ i)) v = 0
  have he : BalancedCircuitOn (n := n) e σ = columnEvent (fun x => P (fun i => x (e i))) := by
    funext W
    apply propext
    unfold BalancedCircuitOn columnEvent P signSum signMatrixRect
    simp_rw [mul_comm]
  rw [he, prob_columnEvent, columnMass_embedding]
  simp only [Fintype.card_fin]
  apply pow_le_pow_left₀ (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin k)).nonneg _)
  exact balanced_pattern_mass_le hp0 hp1 hph hqh hk σ

theorem prob_hasBalancedCircuit_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) {k m n : ℕ} (hk : 0 < k) :
    prob (bernMat p (Fin m) (Fin n)) (HasBalancedCircuit k) ≤
      ((m : ℝ) ^ k * 2 ^ k) * ((k.choose (k / 2) : ℝ) * h ^ k) ^ n := by
  classical
  have hh : 0 ≤ h := hp0.trans hph
  have hcount : Fintype.card (Fin k ↪ Fin m) ≤ m ^ k := by
    have hc := Fintype.card_le_of_injective (fun e : Fin k ↪ Fin m => (e : Fin k → Fin m))
      Function.Embedding.coe_injective
    simpa using hc
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  calc prob (bernMat p (Fin m) (Fin n)) (HasBalancedCircuit k)
      ≤ ∑ e : Fin k ↪ Fin m, prob (bernMat p (Fin m) (Fin n))
        (fun W => ∃ σ : Fin k → Bool, BalancedCircuitOn e σ W) := by
          change prob _ (fun W => ∃ e, ∃ σ, BalancedCircuitOn e σ W) ≤ _
          simpa using prob_exists_le hlaw.nonneg (univ : Finset (Fin k ↪ Fin m))
            (fun e W => ∃ σ : Fin k → Bool, BalancedCircuitOn e σ W)
    _ ≤ ∑ _e : Fin k ↪ Fin m, (2 : ℝ) ^ k * ((k.choose (k / 2) : ℝ) * h ^ k) ^ n := by
      apply sum_le_sum
      intro e _
      calc prob (bernMat p (Fin m) (Fin n)) (fun W => ∃ σ, BalancedCircuitOn e σ W)
          ≤ ∑ σ : Fin k → Bool, prob (bernMat p (Fin m) (Fin n)) (BalancedCircuitOn e σ) := by
            simpa using prob_exists_le hlaw.nonneg (univ : Finset (Fin k → Bool)) (fun σ W => BalancedCircuitOn e σ W)
        _ ≤ ∑ _σ : Fin k → Bool, ((k.choose (k / 2) : ℝ) * h ^ k) ^ n :=
          sum_le_sum fun σ _ => prob_balancedCircuitOn_le hp0 hp1 hph hqh hk e σ
        _ = _ := by simp
    _ ≤ ((m : ℝ) ^ k * 2 ^ k) * ((k.choose (k / 2) : ℝ) * h ^ k) ^ n := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      have hc : (Fintype.card (Fin k ↪ Fin m) : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast hcount
      have hp := mul_le_mul_of_nonneg_right hc
        (show 0 ≤ (2 : ℝ) ^ k * ((k.choose (k / 2) : ℝ) * h ^ k) ^ n by positivity)
      nlinarith only [hp]

end
end NearFair.RefinedCompressible
