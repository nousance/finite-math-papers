module

public import Review.SymmWeightProof.Upper

@[expose] public section

/-! # The weighted upper bound with one constant for all bases `2^κ`, `κ ≤ κ₂` -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmWeight
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem exact_mass_base {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) (κ₂ : ℝ)
    (κ₂0 : 0 ≤ κ₂) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ κ₂ → ∀ (n s : ℕ) (hollow : Bool) (σ : Sym2 (Fin n) → Bool → ℝ), IsSym ((2:ℝ)^κ) σ →
      1 ≤ s → s ≤ n →
      ∑ X ∈ family n s hollow true, bwt σ X ≤ (2:ℝ)^(κ*lead n s + K*((n:ℝ)*s*omega s)) := by
  obtain ⟨β, B, s₀, β0, B0, hs₀, hreg⟩ := exists_regime hc
  obtain ⟨c, c0, hcat⟩ := hN
  let f : ℝ → ℝ := fun κ => 20 + 3*κ + κ*(4*(κ+1)/β+1) + 3*c + κ*c + 2*(7+B) +
    ((7 + B + κ*(4*(κ+1)/β+1)) + κ + 5) + (2+2*κ)*scaleT s₀
  have T1' := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s₀)
  refine ⟨f κ₂, by positivity, ?_⟩
  intro κ κ0 κle n s hollow σ hσ hs hsn
  have mono : f κ ≤ f κ₂ := by simp only [f]; gcongr
  set Dc := κ*(4*(κ+1)/β+1) with hDc
  have Dc0 : 0 ≤ Dc := by positivity
  set Qc := costC β B κ + κ + 5 with hQc
  have Qc0 : 0 ≤ Qc := by have := costC_nonneg β0 B0 κ0.le; positivity
  set K₁ := 20 + 3*κ + Dc + 3*c + κ*c + 2*(7+B) + Qc with hK₁
  have K10 : 0 ≤ K₁ := by positivity
  have fK : K₁ + (2+2*κ)*scaleT s₀ = f κ := by simp only [f, hK₁, hDc, hQc, costC]
  have lift : ∀ x : ℝ, 0 ≤ x → κ*lead n s + (K₁ + (2+2*κ)*scaleT s₀)*x ≤ κ*lead n s + f κ₂*x := by
    intro x hx; rw [fK]; gcongr
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ns : (s:ℝ) ≤ n := by exact_mod_cast hsn
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have Tω := inv_le_omega (Nat.cast_nonneg (α := ℝ) s)
  have T2 := scaleT_le hs
  set T := scaleT s with hT
  set ω := omega s with hω
  have T0 : 0 < T := by linarith
  have ω0 : 0 < ω := lt_of_lt_of_le (by positivity) Tω
  have n0 : (0:ℝ) < n := by linarith
  have s0 : (0:ℝ) < s := by linarith
  set V := (n:ℝ)*s*ω with hV
  have V0 : 0 < V := by positivity
  have lead0 : 0 ≤ lead n s := le_trans (by positivity) (le_max_left _ _)
  have ωT : 1 ≤ ω*T := by rwa [div_le_iff₀ T0] at Tω
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two (lift V V0.le))
  rcases lt_or_ge s s₀ with hlt | hge
  · refine (trivial_mass hsn hs hollow κ0.le hσ).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h1 : T ≤ scaleT s₀ := by
      refine Real.logb_le_logb_of_le one_lt_two (by linarith) ?_
      have : (s:ℝ) ≤ s₀ := by exact_mod_cast hlt.le
      linarith
    have h2 : (n:ℝ)*s ≤ scaleT s₀ * V := by
      calc (n:ℝ)*s = n*s*1 := by ring
        _ ≤ n*s*(ω*T) := by gcongr
        _ ≤ n*s*(ω*scaleT s₀) := by gcongr
        _ = _ := by rw [hV]; ring
    have h3 : (2+2*κ)*((n:ℝ)*s) ≤ (2+2*κ)*(scaleT s₀ * V) := by gcongr
    have h4 : 0 ≤ K₁*V := by positivity
    have h5 : 0 ≤ κ*lead n s := by positivity
    linarith
  · have h := hreg s hge
    obtain ⟨M, e, a, hC, a0, hM, he, ha⟩ := hcat s hs
    have key := exact_param_mass hsn hollow h κ0 hσ (Q := Qc*((s:ℝ)^2/T)) (a := a) (μ := c*((s:ℝ)^2*ω))
      (fun σ hσ => named_mass h κ0.le hσ) (by positivity) a0 (by positivity) hC hM
    refine key.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have sV : (s:ℝ)^2*ω ≤ V := by rw [hV, sq]; gcongr
    have qω : (s:ℝ)/T ≤ s*ω := by
      calc (s:ℝ)/T = s*(1/T) := by ring
        _ ≤ _ := by gcongr
    have nq : (n:ℝ)*(s/T) ≤ V := by
      calc (n:ℝ)*(s/T) ≤ n*(s*ω) := by gcongr
        _ = _ := by rw [hV]; ring
    have sq' : (s:ℝ)*(s/T) ≤ V := le_trans (by gcongr) nq
    have nV : (n:ℝ) ≤ 2*V := by
      have : 1 ≤ 2*(s*ω) := by nlinarith
      calc (n:ℝ) = n*1 := by ring
        _ ≤ n*(2*(s*ω)) := by gcongr
        _ = _ := by rw [hV]; ring
    have b0 : 0 ≤ 7+B := by linarith
    have u1 : (((n:ℝ)-s)/s+1)*batchC β κ s ≤ Dc*V := by
      have : (((n:ℝ)-s)/s+1)*batchC β κ s = Dc*((n:ℝ)*(s/T)) := by
        unfold batchC; rw [← hDc, ← hT]; field_simp; ring
      rw [this]; gcongr
    have u2 : lossC B s*s ≤ (7+B)*V := by
      calc lossC B s*s = (7+B)*((s:ℝ)*(s/T)) := by unfold lossC; ring
        _ ≤ _ := by gcongr
    have u3 : lossC B s*((n:ℝ)-s) ≤ (7+B)*V := by
      calc lossC B s*((n:ℝ)-s) ≤ lossC B s*n := by
            refine mul_le_mul_of_nonneg_left (by linarith) ?_
            unfold lossC; positivity
        _ = (7+B)*((n:ℝ)*(s/T)) := by unfold lossC; ring
        _ ≤ _ := by gcongr
    have u4 : a*s ≤ c*V := by
      calc a*s ≤ c*(s*ω)*s := by gcongr
        _ = c*((s:ℝ)^2*ω) := by ring
        _ ≤ _ := by gcongr
    have u5 : κ*e*s ≤ κ*c*V := by
      calc κ*e*s ≤ κ*(c*(s*ω))*s := by gcongr
        _ = κ*c*((s:ℝ)^2*ω) := by ring
        _ ≤ _ := by gcongr
    have u6 : c*((s:ℝ)^2*ω) ≤ c*V := by gcongr
    have u7 : Qc*((s:ℝ)^2/T) ≤ Qc*V := by
      have : (s:ℝ)^2/T = s*(s/T) := by ring
      rw [this]; gcongr
    have u8 : κ*s ≤ κ*(2*V) := by gcongr; linarith
    have u9 : 0 ≤ (2+2*κ)*scaleT s₀*V := by positivity
    have u10 : 0 ≤ c*V := by positivity
    have u11 : 0 ≤ (7+B)*V := by positivity
    have u12 : 0 ≤ κ*V := by positivity
    have e1 : (K₁ + (2+2*κ)*scaleT s₀)*V = 20*V + 3*(κ*V) + Dc*V + 3*(c*V) + κ*c*V + 2*((7+B)*V) + Qc*V +
        (2+2*κ)*scaleT s₀*V := by rw [hK₁]; ring
    have e2 : (lossC B s + 1 + a + κ)*s/4 = (lossC B s*s + s + a*s + κ*s)/4 := by ring
    unfold rankLoss
    rw [e1, e2]
    linarith

theorem upper_mass_base {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) (κ₂ : ℝ)
    (κ₂0 : 0 ≤ κ₂) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ κ₂ → ∀ (n t : ℕ) (hollow : Bool) (σ : Sym2 (Fin n) → Bool → ℝ), IsSym ((2:ℝ)^κ) σ →
      2 ≤ t → t ≤ n →
      ∑ X ∈ family n t hollow false, bwt σ X ≤ (2:ℝ)^(κ*lead n t + K*((n:ℝ)*t*omega t)) := by
  obtain ⟨K, K0, hK⟩ := exact_mass_base hc hN κ₂ κ₂0
  refine ⟨2*K+2, by positivity, fun κ κ0 κle n t hollow σ hσ ht htn => ?_⟩
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
  have n0 : (0:ℝ) ≤ n := by linarith
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  set V := (n:ℝ)*t*omega t with hV
  have V0 : 0 ≤ V := by positivity
  have L0 : 0 ≤ lead n t := le_trans (by positivity) (le_max_left _ _)
  have one : ∀ s ≤ t, ∑ X ∈ family n s hollow true, bwt σ X ≤ (2:ℝ)^(κ*lead n t + 2*K*V) := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have h1 : ∑ X ∈ family n 0 hollow true, bwt σ X ≤ ((family n 0 hollow true).card : ℝ) := by
        rw [← nsmul_one, ← sum_const]
        exact sum_le_sum fun X _ => prod_le_one₀ (fun z _ => hσ.nonneg _ _) fun z _ => hσ.le_one _ _
      refine (h1.trans (by exact_mod_cast rank_zero_card n hollow)).trans (Real.one_le_rpow one_le_two ?_)
      positivity
    · refine (hK κ κ0 κle n s hollow σ hσ hs0 (hs.trans htn)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs0
      have st : (s:ℝ) ≤ t := by exact_mod_cast hs
      have h1 := mul_le_mul_of_nonneg_left (lead_mono (by linarith) st nt) κ0.le
      have h2 : (n:ℝ)*s*omega s ≤ 2*V := by
        calc (n:ℝ)*s*omega s = n*(s*omega s) := by ring
          _ ≤ n*(2*(t*omega t)) := mul_le_mul_of_nonneg_left (omega_mono s1 st) n0
          _ = _ := by rw [hV]; ring
      have : K*((n:ℝ)*s*omega s) ≤ K*(2*V) := by gcongr
      linarith
  have tV : (t:ℝ) ≤ 2*V := by
    have h1 := inv_le_omega (by linarith : (0:ℝ) ≤ t)
    have h2 := scaleT_le (by omega : 1 ≤ t)
    have h3 := one_le_scaleT (by linarith : (0:ℝ) ≤ t)
    have h4 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
    have h5 : 1 ≤ 2*(t*omega t) := by nlinarith
    calc (t:ℝ) ≤ n*1 := by linarith
      _ ≤ n*(2*(t*omega t)) := by gcongr
      _ = _ := by rw [hV]; ring
  have t2 : (t:ℝ)+1 ≤ (2:ℝ)^(t:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := t))
  calc ∑ X ∈ family n t hollow false, bwt σ X
      ≤ ∑ s ∈ range (t+1), ∑ X ∈ family n s hollow true, bwt σ X :=
        sum_cover _ _ _ _ hσ.bwt_nonneg fun X hX => by
          obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
          simp only [Bool.false_eq_true, ite_false] at h2
          exact ⟨(rational X).rank, mem_range.2 (Nat.lt_succ_of_le h2),
            mem_filter.2 ⟨mem_univ _, h1, by simp⟩⟩
    _ ≤ ∑ _s ∈ range (t+1), (2:ℝ)^(κ*lead n t + 2*K*V) :=
        sum_le_sum fun s hs => one s (Nat.lt_succ_iff.1 (mem_range.1 hs))
    _ = ((t:ℝ)+1) * (2:ℝ)^(κ*lead n t + 2*K*V) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2:ℝ)^(t:ℝ) * (2:ℝ)^(κ*lead n t + 2*K*V) := by gcongr
    _ = (2:ℝ)^((t:ℝ) + (κ*lead n t + 2*K*V)) := by rw [← Real.rpow_add two_pos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end FiniteMath.SymmLaws
