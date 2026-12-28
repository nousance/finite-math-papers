module

public import Review.LostBothProof.Random
public import Review.LostBothProof.Numbers

@[expose] public section

/-!
# Three of the four bounds for random types
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology Nat ENNReal
namespace FiniteMath.LostBoth
open LostTypes LostTypical

def lowEnd (m k h : ℕ) : ℝ := ((m ! : ℝ) * k * h) ^ (1 / ((m:ℝ) - 1))

def highEnd (m k h : ℕ) : ℝ := 2 * (((m-1)! : ℝ) * k * h) ^ (1 / ((m:ℝ) - 1))

theorem up {N : ℕ} {x : ℝ} {S : ℕ∞} (h : S ≤ N) (hx : (N:ℝ) ≤ x) : (S : ℝ≥0∞) ≤ ENNReal.ofReal x := by
  have h1 := ENat.toENNReal_le.mpr h
  rw [ENat.toENNReal_coe] at h1
  refine h1.trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hx

theorem lo {N : ℕ} {x : ℝ} {S : ℕ∞} (h : (N:ℕ∞) ≤ S) (hx : x ≤ N) : ENNReal.ofReal x ≤ (S : ℝ≥0∞) := by
  have h1 := ENat.toENNReal_le.mpr h
  rw [ENat.toENNReal_coe] at h1
  refine le_trans ?_ h1
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hx

/-- The root in both ends. -/
theorem base {r : ℕ} (hr : 1 ≤ r) {f k : ℕ} (hf : 0 < f) (hk : 0 < k) (B : ℝ) :
    ∃ H : ℕ, ∀ h ≥ H, 1 ≤ h ∧ B ≤ ((f:ℝ) * k * h) ^ (1 / (r:ℝ)) ∧
      (0:ℝ) ≤ ((f:ℝ) * k * h) ^ (1 / (r:ℝ)) ∧ (((f:ℝ) * k * h) ^ (1 / (r:ℝ)))^r = (f:ℝ) * k * h := by
  have a1 : (1:ℝ) ≤ (f:ℝ) * k := by exact_mod_cast Nat.mul_pos hf hk
  obtain ⟨H, hH⟩ := root_large hr a1 B
  exact ⟨max H 1, fun h hh => ⟨by omega, hH h (by omega), by positivity, root_pow hr (by positivity)⟩⟩

theorem ends (r k h : ℕ) : lowEnd (r+1) k h = (((r+1)! : ℝ) * k * h) ^ (1 / (r:ℝ)) ∧
    highEnd (r+1) k h = 2 * ((r ! : ℝ) * k * h) ^ (1 / (r:ℝ)) := by
  simp [lowEnd, highEnd]

variable {m : ℕ}

theorem lower_sure (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ENNReal.ofReal ((1-ε) * lowEnd m (Nat.card G) h) ≤ (size G (blend G p w) : ℝ≥0∞) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hr : 1 ≤ r := by omega
  have k0 : 0 < Nat.card G := Nat.card_pos
  rcases le_or_gt 1 ε with e1 | e1
  · refine ⟨0, fun h _ P _ _ => Filter.Eventually.of_forall fun p w _ _ => ?_⟩
    rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
      rw [(ends r _ h).1]; positivity
  obtain ⟨B, hB⟩ := choose_low hr k0 (δ := ε/2) (by linarith) (by linarith)
  obtain ⟨H, hH⟩ := base hr (Nat.factorial_pos (r+1)) k0 (max B (Nat.card G * (r+2) / (ε/2)))
  refine ⟨H, fun h hh P _ hP => ?_⟩
  obtain ⟨h1, big, s0, hs⟩ := hH h hh
  rw [(ends r _ h).1]
  set s := (((r+1)! : ℝ) * (Nat.card G : ℕ) * h) ^ (1 / (r:ℝ)) with s_def
  obtain ⟨n, c, dim, many, le⟩ := hB h s ((le_max_left _ _).trans big) hs
  refine (sure_low hr hP.density dim many).mono fun p hp w hw tw => ?_
  refine lo (hp w hw tw).le (le_trans ?_ le)
  have := (div_le_iff₀ (by linarith)).mp ((le_max_right _ _).trans big)
  linarith

theorem lower_near (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      0 < Measure.pi (fun _ : Fin h => P) {p | ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (size G (blend G p w) : ℝ≥0∞) ≤ ENNReal.ofReal ((1+ε) * lowEnd m (Nat.card G) h)} := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hr : 1 ≤ r := by omega
  have k0 : 0 < Nat.card G := Nat.card_pos
  obtain ⟨H, hH⟩ := base hr (Nat.factorial_pos (r+1)) k0
    ((Nat.card G * (loss r + 4) + r * Nat.card G : ℝ) / ε)
  refine ⟨H, fun h hh P _ hP => ?_⟩
  obtain ⟨h1, big, s0, hs⟩ := hH h hh
  rw [(ends r _ h).1]
  set s := (((r+1)! : ℝ) * (Nat.card G : ℕ) * h) ^ (1 / (r:ℝ)) with s_def
  obtain ⟨n, n2, even, few, le⟩ := choose_even hr k0 s0 hs
  have big := (div_le_iff₀ hε).mp big
  refine pos_iff_ne_zero.mpr fun z => likely_low hr hP n2 even few (measure_mono_null (fun p hp => ?_) z)
  intro w hw tw
  exact up (hp w hw tw) (le.trans (by linarith))

theorem upper_near (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      0 < Measure.pi (fun _ : Fin h => P) {p | ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ENNReal.ofReal ((1-ε) * highEnd m (Nat.card G) h) ≤ (size G (blend G p w) : ℝ≥0∞)} := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hr : 1 ≤ r := by omega
  have k0 : 0 < Nat.card G := Nat.card_pos
  obtain ⟨H, hH⟩ := base hr (Nat.factorial_pos r) k0
    (max ((Nat.card G : ℝ) * r) ((Nat.card G * r : ℝ) / ε))
  refine ⟨H, fun h hh P _ hP => ?_⟩
  obtain ⟨h1, big, s0, hs⟩ := hH h hh
  rw [(ends r _ h).2]
  set s := ((r ! : ℝ) * (Nat.card G : ℕ) * h) ^ (1 / (r:ℝ)) with s_def
  obtain ⟨M, few, le⟩ := choose_high hr k0 s0 hs ((le_max_left _ _).trans big)
  have big := (div_le_iff₀ hε).mp ((le_max_right _ _).trans big)
  refine pos_iff_ne_zero.mpr fun z => likely_high hr hP few (measure_mono_null (fun p hp => ?_) z)
  intro w hw tw
  refine lo (hp w hw tw) ?_
  push_cast at le ⊢
  linarith

end FiniteMath.LostBoth
