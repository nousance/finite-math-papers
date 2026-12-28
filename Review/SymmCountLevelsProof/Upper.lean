module

public import Review.SymmCountLevelsProof.Exact

@[expose] public section

/-! # The upper bound for one exact rank, given the catalogue of Theorem 10.1 -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

/-- `T_s = log₂ (s+2)`. -/
def scaleT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * scaleT s) / scaleT s)

theorem one_le_scaleT {s : ℝ} (hs : 0 ≤ s) : 1 ≤ scaleT s := by
  unfold scaleT
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith

theorem inv_le_omega {s : ℝ} (hs : 0 ≤ s) : 1/scaleT s ≤ omega s := by
  have h1 := one_le_scaleT hs
  have h2 : 1 ≤ Real.logb 2 (2*scaleT s) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  refine Real.le_sqrt_of_sq_le ?_
  calc (1/scaleT s)^2 = 1/scaleT s * (1/scaleT s) := sq _
    _ ≤ 1/scaleT s * 1 := by gcongr; rw [div_le_one (by linarith)]; exact h1
    _ ≤ _ := by rw [mul_one]; gcongr

theorem scaleT_le {s : ℕ} (hs : 1 ≤ s) : scaleT s ≤ 2*s := by
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  unfold scaleT
  rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
  have h10 : s + 2 ≤ 2^(2*s) := by
    have : s < 2^s := Nat.lt_two_pow_self
    rw [pow_mul', sq]; nlinarith
  have h11 : (2:ℝ)^(2*(s:ℝ)) = ((2^(2*s) : ℕ) : ℝ) := by
    rw [show 2*(s:ℝ) = ((2*s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; rfl
  rw [h11]; exact_mod_cast h10

/-- The catalogue bounds from Theorem 10.1 used in the count. -/
def Catalogues : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℕ, 1 ≤ s → ∃ (M e : ℕ) (a : ℝ), CatalogueAt s M e a ∧ 0 ≤ a ∧
    (M:ℝ) ≤ (2:ℝ)^(c*((s:ℝ)^2*omega s)) ∧ (e:ℝ) ≤ c*(s*omega s) ∧ a ≤ c*(s*omega s)

theorem trivial_count (n s : ℕ) (hsn : s ≤ n) (hs : 1 ≤ s) (hollow : Bool) :
    ((family n s hollow true).card : ℝ) ≤ (2:ℝ)^(3*((n:ℝ)*s)) := by
  have h1 : ∀ U : Board s, lists U (n-s) ≤ 2^(s*(n-s)) := fun U => by
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp [← pow_mul]
  have h2 : (pivots s).card ≤ 2^(s*s) := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    simp [← pow_mul]
  have h3 : (family n s hollow true).card ≤ 2^n * (2^(s*s) * 2^(s*(n-s))) := by
    refine (pivot_sum n s hollow).trans (Nat.mul_le_mul (Nat.choose_le_two_pow n s) ?_)
    refine (sum_le_card_nsmul _ _ _ fun U _ => h1 U).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h2
  have h4 : 2^n * (2^(s*s) * 2^(s*(n-s))) ≤ 2^(3*(n*s)) := by
    rw [← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    have e : s*s + s*(n-s) = s*n := by rw [← Nat.mul_add]; congr 1; omega
    rw [e]; nlinarith
  rw [show 3*((n:ℝ)*s) = ((3*(n*s) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact_mod_cast h3.trans h4

set_option maxHeartbeats 2000000 in
theorem exact_upper {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n s : ℕ) (hollow : Bool), 1 ≤ s → s ≤ n →
      ((family n s hollow true).card : ℝ) ≤ (2:ℝ)^(lead n s + K*((n:ℝ)*s*omega s)) := by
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
  obtain ⟨s₂, h₂1, hs₂⟩ := eventually_scale β 4096 β0
  set s₀ := max s₁ s₂ with hs₀
  refine ⟨14 + 4/β + 4*cN + 2*B + E + 3*scaleT s₀, ?_, ?_⟩
  · have := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s₀)
    positivity
  intro n s hollow hs hsn
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ns : (s:ℝ) ≤ n := by exact_mod_cast hsn
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have T1' := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s₀)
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
  rcases lt_or_ge s s₀ with hlt | hge
  · refine (trivial_count n s hsn hs hollow).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h1 : T ≤ scaleT s₀ := by
      refine Real.logb_le_logb_of_le one_lt_two (by linarith) ?_
      have : (s:ℝ) ≤ s₀ := by exact_mod_cast hlt.le
      linarith
    have h2 : (n:ℝ)*s ≤ scaleT s₀ * V := by
      calc (n:ℝ)*s = n*s*1 := by ring
        _ ≤ n*s*(ω*T) := by gcongr
        _ ≤ n*s*(ω*scaleT s₀) := by gcongr
        _ = _ := by rw [hV]; ring
    have h3 : 0 ≤ (14 + 4/β + 4*cN + 2*B + E)*V := by positivity
    nlinarith
  · obtain ⟨x1, hτx⟩ := hs₂ s ((le_max_right _ _).trans hge)
    change T^2 ≤ _ at hτx
    set x := (s:ℝ)^β with hx
    have x0 : 0 < x := by linarith
    have lx : Real.logb 2 x = β * Real.logb 2 s := Real.logb_rpow_eq_mul_logb_of_pos s0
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
    refine (exact_param n hsn hollow hs (hR s ((le_max_left _ _).trans hge)) hB a0 L
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro h; rw [h] at Lp; simp at Lp)) hη hQ hC hM).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    -- all losses against `V`
    have sV : (s:ℝ)^2*ω ≤ V := by rw [hV, sq]; gcongr
    have sT : (s:ℝ)^2/T ≤ V := by
      calc (s:ℝ)^2/T = (s:ℝ)^2*(1/T) := by ring
        _ ≤ (s:ℝ)^2*ω := by gcongr
        _ ≤ V := sV
    have nV : (n:ℝ) ≤ 2*V := by
      have : 1 ≤ 2*(s*ω) := by nlinarith
      calc (n:ℝ) = n*1 := by ring
        _ ≤ n*(2*(s*ω)) := by gcongr
        _ = _ := by rw [hV]; ring
    have t1 : (s:ℝ)^(1-β) ≤ s*ω := by
      have h1 : (s:ℝ)^(1-β) = s/x := by rw [hx, Real.rpow_sub s0, Real.rpow_one]
      have h2 : T ≤ x := by nlinarith
      rw [h1]
      calc (s:ℝ)/x ≤ s/T := by gcongr
        _ = s*(1/T) := by ring
        _ ≤ _ := by gcongr
    have u1 : (s:ℝ)*(s/L) ≤ 4/β*V := by
      calc (s:ℝ)*(s/L) ≤ s*(s/(β/4*T)) := by gcongr
        _ = 4/β*((s:ℝ)^2/T) := by field_simp
        _ ≤ _ := by gcongr
    have u2 : B*(s:ℝ)^(1-β)*s ≤ B*V := by
      calc _ ≤ B*(s*ω)*s := by gcongr
        _ = B*((s:ℝ)^2*ω) := by ring
        _ ≤ _ := by gcongr
    have u3 : B*(s:ℝ)^(1-β)*((n:ℝ)-s) ≤ B*V := by
      calc _ ≤ B*(s*ω)*n := by gcongr; linarith
        _ = _ := by rw [hV]; ring
    have u4 : a*s ≤ cN*V := by
      calc a*s ≤ cN*(s*ω)*s := by gcongr
        _ = cN*((s:ℝ)^2*ω) := by ring
        _ ≤ _ := by gcongr
    have u5 : (e:ℝ)*s ≤ cN*V := by
      calc (e:ℝ)*s ≤ cN*(s*ω)*s := by gcongr
        _ = cN*((s:ℝ)^2*ω) := by ring
        _ ≤ _ := by gcongr
    have u6 : cN*((s:ℝ)^2*ω) ≤ cN*V := by gcongr
    have u7 : E*((s:ℝ)^2/T) ≤ E*V := by gcongr
    have u8 : 0 ≤ scaleT s₀ * V := by positivity
    have u9 : 0 ≤ cN*V := by positivity
    have u10 : 0 ≤ B*V := by positivity
    nlinarith

end FiniteMath.SymmCount
