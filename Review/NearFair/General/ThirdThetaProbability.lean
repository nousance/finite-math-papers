module

public import Review.NearFair.General.ThirdThetaCover

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem prob_thetaIndependentCircuit_le {m n r : ℕ} (hr : r = 4 ∨ r = 6)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h) :
    prob (bernMat p (Fin m) (Fin n)) (ThetaIndependentCircuit r) ≤
      (480 * 2 ^ r : ℝ) * (m : ℝ) ^ (6 + r) * ((9 / 128 : ℝ) * (2 * h) ^ 12) ^ n := by
  classical
  let L := ThetaLabel m × ((Fin r ↪ Fin m) × (Fin r → Bool))
  let E := fun l : L => fun W : Fin m → Fin n → Bool =>
    embeddedRelation l.2.1 (fun i => copySign (l.2.2 i)) ∉ thetaSpace l.1 ∧
      columnEvent (thetaLabelPattern l.1) W ∧ BalancedCircuitOn l.2.1 l.2.2 W ∧
        NoProportionalRows (signMatrixRect W)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hcover : ∀ W, ThetaIndependentCircuit r W → ∃ l ∈ (univ : Finset L), E l W := by
    rintro W ⟨l, b, τ, hw⟩
    exact ⟨(l, b, τ), mem_univ _, hw⟩
  have hUnion := (prob_mono hlaw.nonneg hcover).trans (prob_exists_le hlaw.nonneg univ E)
  have hh : 0 ≤ h := hp0.trans hph
  have hb (l : L) : prob (bernMat p (Fin m) (Fin n)) (E l) ≤
      ((9 / 128 : ℝ) * (2 * h) ^ 12) ^ n := by
    by_cases hi : embeddedRelation l.2.1 (fun i => copySign (l.2.2 i)) ∉ thetaSpace l.1
    · exact (prob_mono hlaw.nonneg (fun W (hW : E l W) => hW.2)).trans
        (theta_circuit_pairless_probability hr hp0 hp1 hph hqh l.1 l.2.1 l.2.2 hi)
    · apply prob_le_of_event_false hp0 hp1 (by positivity)
      intro W hW
      exact hi hW.1
  have hθ : (Fintype.card (ThetaLabel m) : ℝ) ≤ 480 * (m : ℝ) ^ 6 := by
    rw [card_thetaLabel]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow m 6) (by norm_num)
  have hEmb : (Fintype.card (Fin r ↪ Fin m) : ℝ) ≤ (m : ℝ) ^ r := by
    exact_mod_cast (show Fintype.card (Fin r ↪ Fin m) ≤ m ^ r from by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_le_of_injective (fun e : Fin r ↪ Fin m => (e : Fin r → Fin m))
          Function.Embedding.coe_injective)
  have hcard : (Fintype.card L : ℝ) ≤ (480 * 2 ^ r : ℝ) * (m : ℝ) ^ (6 + r) := by
    have hc : Fintype.card L = Fintype.card (ThetaLabel m) *
        (Fintype.card (Fin r ↪ Fin m) * 2 ^ r) := by
      change Fintype.card (ThetaLabel m × ((Fin r ↪ Fin m) × (Fin r → Bool))) = _
      rw [Fintype.card_prod]
      congr 1
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ (480 * (m : ℝ) ^ 6) * ((m : ℝ) ^ r * 2 ^ r) :=
           mul_le_mul hθ (mul_le_mul_of_nonneg_right hEmb (by positivity)) (by positivity) (by positivity)
         _ = (480 * 2 ^ r : ℝ) * (m : ℝ) ^ (6 + r) := by rw [pow_add]; ring
  have hs := hUnion.trans (sum_le_sum (fun l _ => hb l))
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hcard (by positivity))

theorem uniformExp_thetaIndependentCircuit {r : ℕ} (hr : r = 4 ∨ r = 6) :
    UniformExp (fun n p => prob (bernMat p (Fin n) (Fin n))
      (ThetaIndependentCircuit r)) (73 / 1000) := by
  have hpoly := uniformExp_poly (a := (29 : ℝ) / 400) (b := (73 : ℝ) / 1000)
    (B := 480 * 2 ^ r) (by norm_num) (by norm_num) (by positivity) (6 + r)
    (uniformExp_geometric (by norm_num : (0 : ℝ) ≤ 29 / 400))
  apply uniformExp_of_le (w₀ := 1 / 1000) (N₀ := 0) (by norm_num) _ hpoly
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hph : p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).1]
  have hbase : (9 / 128 : ℝ) * (2 * (501 / 1000)) ^ 12 ≤ 29 / 400 := by norm_num
  exact (prob_thetaIndependentCircuit_le hr hp0 hp1 hph hqh).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase n) (by positivity))

theorem prob_thetaRetainedRemainder_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hph : p ≤ h) (hqh : 1 - p ≤ h) :
    prob (bernMat p (Fin (m + 2)) (Fin n)) ThetaRetainedRemainder ≤
      480 * ((m : ℝ) + 2) ^ 6 * (h ^ 2) ^ n *
        prob (bernMat p (Fin m) (Fin n)) ThirdRectangularEvent := by
  classical
  let E := fun l : ThetaLabel (m + 2) => fun W : Fin (m + 2) → Fin n → Bool =>
    ThirdRectangularEvent (thetaDrop l W) ∧ columnEvent (thetaLabelPattern l) W
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 2)) (Fin n)
  have hcover : ∀ W, ThetaRetainedRemainder W → ∃ l ∈ univ, E l W := by
    rintro W ⟨l, hl⟩
    exact ⟨l, mem_univ _, hl⟩
  have hUnion := (prob_mono hlaw.nonneg hcover).trans (prob_exists_le hlaw.nonneg univ E)
  have hs := hUnion.trans (sum_le_sum (fun l _ =>
    prob_thetaDrop_and_le hp0 hp1 hh hph hqh l ThirdRectangularEvent))
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  have hθ : (Fintype.card (ThetaLabel (m + 2)) : ℝ) ≤ 480 * ((m : ℝ) + 2) ^ 6 := by
    rw [card_thetaLabel]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hc : ((m + 2).choose 6 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 6 :=
      by exact_mod_cast Nat.choose_le_pow (m + 2) 6
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 480)
  have hP0 := prob_nonneg (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg ThirdRectangularEvent
  calc _ ≤ _ := hs
       _ ≤ (480 * ((m : ℝ) + 2) ^ 6) * ((h ^ 2) ^ n *
           prob (bernMat p (Fin m) (Fin n)) ThirdRectangularEvent) :=
         mul_le_mul_of_nonneg_right hθ (mul_nonneg (by positivity) hP0)
       _ = _ := by ring

end
end NearFair.General
