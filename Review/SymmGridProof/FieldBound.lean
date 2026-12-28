module

public import Review.SymmGridProof.Catalogue
public import Review.SymmGridProof.Upper
public import Review.SymmCatalogueProof.Theorem

@[expose] public section

/-! # The upper bound over a number field, assuming only the cited theorem -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}

/-- The error scale at a bounded multiple. -/
theorem omega_scale {s : ℕ} (hs : 1 ≤ s) (r : ℕ) (hr : 1 ≤ r) :
    omega ((s*r : ℕ):ℝ) ≤ (1+r) * omega s := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have T1 := one_le_scaleT (by linarith : (0:ℝ) ≤ s)
  have hT : scaleT s ≤ scaleT ((s*r : ℕ):ℝ) := by
    refine Real.logb_le_logb_of_le one_lt_two (by linarith) ?_
    push_cast; nlinarith
  have lr : ∀ m : ℕ, Real.logb 2 (1+m) ≤ m := by
    intro m
    have : (0:ℝ) < 1 + m := by positivity
    rw [Real.logb_le_iff_le_rpow one_lt_two this, Real.rpow_natCast]
    have := Nat.lt_two_pow_self (n := m)
    exact_mod_cast (by omega : 1 + m ≤ 2^m)
  have hT2 : scaleT ((s*r : ℕ):ℝ) ≤ scaleT s * (1+r) := by
    have h1 : (((s*r : ℕ):ℝ) + 2) ≤ (s+2)*(1+r) := by push_cast; nlinarith
    calc scaleT ((s*r : ℕ):ℝ) ≤ Real.logb 2 ((s+2)*(1+r)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      _ = scaleT s + Real.logb 2 (1+r) := by rw [Real.logb_mul (by positivity) (by positivity)]; rfl
      _ ≤ scaleT s + r := by linarith [lr r]
      _ ≤ _ := by nlinarith
  have l1 : 1 ≤ Real.logb 2 (2*scaleT s) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  have hl : Real.logb 2 (2*scaleT ((s*r : ℕ):ℝ)) ≤ (1+r)*Real.logb 2 (2*scaleT s) := by
    calc _ ≤ Real.logb 2 ((2*scaleT s)*(1+r)) := Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
      _ = Real.logb 2 (2*scaleT s) + Real.logb 2 (1+r) := Real.logb_mul (by positivity) (by positivity)
      _ ≤ Real.logb 2 (2*scaleT s) + r := by linarith [lr r]
      _ ≤ _ := by nlinarith
  unfold omega
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  calc _ ≤ (1+r)*Real.logb 2 (2*scaleT s)/scaleT s := by
        gcongr
    _ ≤ (1+r)^2*Real.logb 2 (2*scaleT s)/scaleT s := by
        gcongr; nlinarith
    _ = _ := by ring

theorem catalogues_transfer (hn : 3*Γ.size*l ≤ n₀) (c1 : 1 ≤ c₀) (hc : Γ.size ≤ c₀) (hΓ : Γ.Int b c₀)
    (h : Catalogues) : CataloguesK b Γ n₀ c₀ := by
  obtain ⟨c, c0, h⟩ := h
  have z1 := Γ.size_pos
  have r1 : (1:ℝ) ≤ Γ.size := by exact_mod_cast z1
  refine ⟨c*(Γ.size^2*(1+Γ.size)), by positivity, fun s hs => ?_⟩
  obtain ⟨M, e, a, h1, a0, h2, h3, h4⟩ := h (s*Γ.size) (Nat.mul_pos hs z1)
  have ω0 : 0 ≤ omega s := Real.sqrt_nonneg _
  have hω := omega_scale hs Γ.size z1
  have small : c*(((s*Γ.size : ℕ):ℝ)*omega ((s*Γ.size : ℕ):ℝ)) ≤ c*(Γ.size^2*(1+Γ.size))*(s*omega s) := by
    calc c*(((s*Γ.size : ℕ):ℝ)*omega ((s*Γ.size : ℕ):ℝ)) ≤ c*(((s*Γ.size : ℕ):ℝ)*((1+Γ.size)*omega s)) := by gcongr
      _ = c*(Γ.size*(1+Γ.size))*(s*omega s) := by push_cast; ring
      _ ≤ _ := by gcongr; nlinarith
  refine ⟨M, e, a, catalogue_transfer hs hn c1 hc hΓ h1, a0, h2.trans ?_, h3.trans small, h4.trans small⟩
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  calc c*(((s*Γ.size : ℕ):ℝ)^2*omega ((s*Γ.size : ℕ):ℝ)) ≤ c*(((s*Γ.size : ℕ):ℝ)^2*((1+Γ.size)*omega s)) := by gcongr
    _ = _ := by push_cast; ring

/-- The weighted upper bound over a number field, for a pool of integral elements. -/
theorem field_bound (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (b : Module.Basis (Fin l) ℚ K)
    (Γ : Pool K) (B : ℕ) (hΓ : Γ.Int b B) (κ₂ : ℝ) (κ₂0 : 0 ≤ κ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ κ₂ → ∀ (n t : ℕ) (σ : Fin n → Fin n → Γ.Sym → ℝ),
      IsSym Γ ((2:ℝ)^κ) σ → 2 ≤ t → t ≤ n →
      ∑ X ∈ family Γ n t false, bwt σ X ≤ (2:ℝ)^(κ*lead n t + C*((n:ℝ)*t*omega t)) := by
  obtain ⟨c, hc⟩ := character_bias_sample p Cf hFR
  have h := naming_of_inputs hc (peeling_input p (Fact.out : p.Prime).two_le) (short_input Cf hFR)
  have z1 := Γ.size_pos
  have hΓ' : Γ.Int b (Γ.size + B) := ⟨fun x => (hΓ.1 x).mono (Nat.le_add_left _ _), hΓ.2.mono (Nat.le_add_left _ _)⟩
  exact upper_mass hc (by nlinarith : l ≤ 3*Γ.size*l) (by omega : 1 ≤ Γ.size + B) hΓ'
    (catalogues_transfer le_rfl (by omega) (Nat.le_add_right _ _) hΓ' (catalogues_of_naming h)) κ₂ κ₂0

end FiniteMath.SymmGrid
