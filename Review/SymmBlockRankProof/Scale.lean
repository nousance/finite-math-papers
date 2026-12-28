module

public import Review.SymmBlockRankProof.Block
public import Review.SymmCatalogueProof.Theorem

@[expose] public section

/-! # The parameters of the pivot count at a large order -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

/-- Everything the level count needs at one order, all losses at most `K` times `s ω_s`. -/
structure Params (β B K : ℝ) (s L : ℕ) : Prop where
  one : 1 ≤ s
  rect : RectangleAt β 869 B s
  L1 : 1 ≤ L
  heavy : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4
  seed : (s:ℝ)/L ≤ K*(s*omega s)
  loss : B*(s:ℝ)^(1-β) ≤ K*(s*omega s)
  log : scaleT s ≤ K*(s*omega s)
  unit : 1 ≤ K*(s*omega s)
  names : ∃ (M e : ℕ) (a Q μ : ℝ), NamedAt s Q ∧ CatalogueAt s M e a ∧ 0 ≤ a ∧ (M:ℝ) ≤ (2:ℝ)^μ ∧
    a ≤ K*(s*omega s) ∧ (e:ℝ) ≤ K*(s*omega s) ∧ Q ≤ K*(s*omega s)*s ∧ μ ≤ K*(s*omega s)*s

set_option maxHeartbeats 2000000 in
theorem params {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) :
    ∃ β B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ ∀ Λ : ℝ, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∃ L : ℕ, Λ ≤ L ∧ Params β B K s L := by
  obtain ⟨β, β0, hrect⟩ := rectangle_of_charBound hc
  obtain ⟨B₁, s₁, hR₁⟩ := hrect 869 (by norm_num)
  obtain ⟨E₁, hE₁⟩ := named_count hc
  obtain ⟨cN, cN0, hcat⟩ := hN
  set B := max B₁ 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  have hR : ∀ s : ℕ, s₁ ≤ s → RectangleAt β 869 B s := by
    intro s hs X Y _ _ _ _ C h1 h2 E h3 δ h4 h5
    obtain ⟨X', Y', a1, a2, a3, a4, a5, a6⟩ := hR₁ s hs X Y C h1 h2 E h3 δ h4 h5
    have : B₁ * (s:ℝ)^(1-β) ≤ B * (s:ℝ)^(1-β) := by gcongr; exact le_max_left _ _
    exact ⟨X', Y', a1, a2, a3, a4, a5.trans this, a6.trans this⟩
  set E := max E₁ 0 with hEdef
  have hE0 : 0 ≤ E := le_max_right _ _
  refine ⟨β, B, 4/β + cN + B + E + 2, hB, by positivity, fun Λ => ?_⟩
  obtain ⟨s₂, h₂1, hs₂⟩ := eventually_scale β (max 4096 ((2:ℝ)^(Λ+3))) β0
  obtain ⟨s₃, h₃1, hs₃⟩ := eventually_scale (1:ℝ) 1 one_pos
  refine ⟨max s₁ (max s₂ s₃), fun s hge => ?_⟩
  have g1 := (le_max_left _ _).trans hge
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hge)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hge)
  have hs : 1 ≤ s := h₂1.trans g2
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have Tω := inv_le_omega (Nat.cast_nonneg (α := ℝ) s)
  have T2 := scaleT_le hs
  have hT2 := (hs₃ s g3).2
  rw [Real.rpow_one] at hT2
  change scaleT s ^2 ≤ _ at hT2
  set T := scaleT s with hT
  set ω := omega s with hω
  have T0 : 0 < T := by linarith
  have ω0 : 0 < ω := lt_of_lt_of_le (by positivity) Tω
  have s0 : (0:ℝ) < s := by linarith
  have ωT : 1 ≤ ω*T := by rwa [div_le_iff₀ T0] at Tω
  set V := (s:ℝ)*ω with hV
  have V0 : 0 < V := by positivity
  have hsT : (s:ℝ)/T ≤ V := by
    calc (s:ℝ)/T = s*(1/T) := by ring
      _ ≤ V := mul_le_mul_of_nonneg_left Tω s0.le
  obtain ⟨x1', hτx⟩ := hs₂ s g2
  have x1 := (le_max_left _ _).trans x1'
  have x2 := (le_max_right _ _).trans x1'
  change T^2 ≤ _ at hτx
  set x := (s:ℝ)^β with hx
  have x0 : 0 < x := by linarith
  have lx : Real.logb 2 x = β * Real.logb 2 s := Real.logb_rpow_eq_mul_logb_of_pos s0
  have lxΛ : Λ + 3 ≤ Real.logb 2 x := by rwa [Real.le_logb_iff_rpow_le one_lt_two x0]
  have lx12 : 12 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le one_lt_two x0]
    calc (2:ℝ)^(12:ℝ) = 4096 := by
          rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ x := x1
  have Tls : T ≤ 2*Real.logb 2 s := by
    have s2 : (2:ℝ) ≤ s := by
      have : s ≠ 1 := by
        rintro rfl
        rw [hx, Nat.cast_one, Real.one_rpow] at x1; norm_num at x1
      have : 2 ≤ s := by omega
      exact_mod_cast this
    have : Real.logb 2 ((s:ℝ)^2) = 2*Real.logb 2 s := by rw [Real.logb_pow]; norm_num
    rw [← this]; exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
  set L := ⌊Real.logb 2 x - 2⌋₊ with hL
  have L1 : (L:ℝ) ≤ Real.logb 2 x - 2 := Nat.floor_le (by linarith)
  have L2 : Real.logb 2 x - 3 ≤ L := by
    have := Nat.lt_floor_add_one (Real.logb 2 x - 2); linarith
  have L3 : β/4*T ≤ L := by
    have : β*T ≤ β*(2*Real.logb 2 s) := by gcongr
    rw [lx] at L2 lx12; nlinarith
  have Lp : (0:ℝ) < L := lt_of_lt_of_le (by positivity) L3
  have hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4 := by
    rw [Real.rpow_neg s0.le, ← hx, inv_pow, le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    have h1 : (2:ℝ)^L * 4 ≤ x := by
      calc (2:ℝ)^L*4 = (2:ℝ)^((L:ℝ)+2) := by
            rw [Real.rpow_add two_pos, Real.rpow_natCast]; norm_num
        _ ≤ (2:ℝ)^(Real.logb 2 x) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = x := Real.rpow_logb two_pos (by norm_num) x0
    rw [inv_mul_le_iff₀ x0, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hQ : NamedAt s (E*((s:ℝ)^2/T)) := by
    intro d r hd m₁ m₂ H₁ H₂ h1 h2 Λ₁ Λ₂ l1 l2 l3 l4
    refine (hE₁ s d r hd m₁ m₂ H₁ H₂ h1 h2 Λ₁ Λ₂ l1 l2 l3 l4).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have : E₁*((s:ℝ)^2/T) ≤ E*((s:ℝ)^2/T) := by gcongr; exact le_max_left _ _
    change _ + E₁*((s:ℝ)^2/T) ≤ _
    linarith
  obtain ⟨M, e, a, hC, a0, hM, he, ha⟩ := hcat s hs
  have pβ : 0 ≤ 4/β := by positivity
  have mono : ∀ q : ℝ, q ≤ 4/β + cN + B + E + 2 → q*V ≤ (4/β + cN + B + E + 2)*V := fun q h => by gcongr
  refine ⟨L, by linarith, hs, hR s g1, by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro h; rw [h] at Lp; simp at Lp), hη,
    ?_, ?_, ?_, ?_, M, e, a, _, cN*((s:ℝ)^2*ω), hQ, hC, a0, hM, ha.trans (mono _ (by linarith)), he.trans (mono _ (by linarith)), ?_, ?_⟩
  · refine le_trans ?_ (mono (4/β) (by linarith))
    calc (s:ℝ)/L ≤ s/(β/4*T) := by gcongr
      _ = 4/β*(s/T) := by field_simp
      _ ≤ _ := by gcongr
  · refine le_trans ?_ (mono B (by linarith))
    have h1 : (s:ℝ)^(1-β) = s/x := by rw [hx, Real.rpow_sub s0, Real.rpow_one]
    have h2 : T ≤ x := by nlinarith
    rw [h1]; gcongr
    calc (s:ℝ)/x ≤ s/T := by gcongr
      _ ≤ _ := hsT
  · refine le_trans ?_ (mono 1 (by linarith))
    rw [one_mul]; refine le_trans ?_ hsT
    rw [le_div_iff₀ T0]; nlinarith
  · refine le_trans ?_ (mono 2 (by linarith))
    nlinarith
  · have h1 : (s:ℝ)^2/T = (s/T)*s := by ring
    calc E*((s:ℝ)^2/T) = E*(s/T)*s := by rw [h1]; ring
      _ ≤ E*V*s := by gcongr
      _ ≤ _ := by have := mono E (by linarith); gcongr
  · calc cN*((s:ℝ)^2*ω) = cN*V*s := by rw [hV]; ring
      _ ≤ _ := by have := mono cN (by linarith); gcongr

end FiniteMath.SymmBlockRank
