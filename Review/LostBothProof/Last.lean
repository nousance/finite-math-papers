module

public import Review.LostBothProof.Main
public import Review.LostBothProof.Sure

@[expose] public section

/-!
# The upper bound for almost all types
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology Nat ENNReal
namespace FiniteMath.LostBoth
open LostTypes LostTypical
open LostRandom (Poly fixed)

variable {r h : ℕ} {G : Subgroup (Equiv.Perm (Fin (r+1)))} {P : Measure (Simplex (Fin (r+1)))}

/-- Almost surely the coordinates are independent over a countable field. -/
theorem independent [IsProbabilityMeasure P] (hP : hasDensity P) (K : Subfield ℝ) [Countable K] :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ Q : MvPolynomial (Fin h × Fin r) K,
      MvPolynomial.eval₂ K.subtype (fun x => flat (p x.1).1 x.2) Q = 0 → Q = 0 := by
  have : Countable (MvPolynomial (Fin h × Fin r) K) :=
    (AddMonoidAlgebra.coeffEquiv (R := K) (M := Fin h × Fin r →₀ ℕ)).injective.countable
  refine ae_all_iff.mpr fun Q => ?_
  by_cases Q0 : Q = 0
  · exact Filter.Eventually.of_forall fun _ _ => Q0
  have ne : MvPolynomial.map K.subtype Q ≠ 0 := fun h => Q0
    (MvPolynomial.map_injective _ K.subtype.injective (by rw [h, map_zero]))
  refine (generic_flat hP ne).mono fun p hp h0 => absurd ?_ hp
  rw [MvPolynomial.eval_map]; exact h0

/-- Sums of squares. -/
theorem certificate_of {D : ℕ} {W : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} (S : Fin h → Fin r → ℝ)
    (only : ∀ x : Fin r → ℝ, (∀ f ∈ fixed W D, (∀ i, MvPolynomial.eval (S i) f = 0) →
      MvPolynomial.eval x f = 0) → ∃ i, ∃ g ∈ W, x = g (S i)) :
    ∃ F ∈ fixed W (2*D), (∀ x, 0 ≤ MvPolynomial.eval x F) ∧
      ∀ x, MvPolynomial.eval x F = 0 ↔ ∃ i, ∃ g ∈ W, x = g (S i) := by
  let U : Submodule ℝ (Poly r) := fixed W D ⊓ ⨅ i, LinearMap.ker (MvPolynomial.aeval (S i) : Poly r →ₐ[ℝ] ℝ).toLinearMap
  have mU (f : Poly r) : f ∈ U ↔ f ∈ fixed W D ∧ ∀ i, MvPolynomial.eval (S i) f = 0 := by
    simp [U, Submodule.mem_inf, Submodule.mem_iInf, MvPolynomial.coe_aeval_eq_eval]
  have : FiniteDimensional ℝ U := Submodule.finiteDimensional_of_le (S₂ := fixed W D) inf_le_left
  let b := Module.finBasis ℝ U
  have hb (i) := (mU _).mp (b i).2
  refine ⟨∑ i, (b i).1^2, ⟨?_, fun g hg x => ?_⟩, fun x => ?_, fun x => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hb i).1.1)
  · simp only [map_sum, map_pow, (hb _).1.2 g hg]
  · simp only [map_sum, map_pow]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · simp only [map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    constructor
    · intro H
      refine only x fun f hf h0 => ?_
      have e := congrArg Subtype.val (b.sum_repr ⟨f, (mU f).mpr ⟨hf, h0⟩⟩)
      rw [Submodule.coe_sum] at e
      rw [← show _ = f from e, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Submodule.coe_smul, MvPolynomial.smul_eval, pow_eq_zero_iff two_ne_zero |>.mp (H i (Finset.mem_univ i)),
        mul_zero]
    · rintro ⟨i, g, hg, rfl⟩ l _
      rw [(hb l).1.2 g hg, (hb l).2 i]; simp

/-- Upper bound, almost surely. -/
theorem sure_high (hr : 1 ≤ r) [IsProbabilityMeasure P] (hP : hasDensity P) (hh : 0 < h) {d : ℕ} (hd : 1 ≤ d)
    (few : h ≤ (Nat.card G)^(r-1) * (d-1+r).choose r) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size G (blend G p w) ≤ ((2 * (Nat.card G * (d+r)) : ℕ) : ℕ∞) := by
  have Z := only_targets (G := linear G) (Ω := body r) hr body_center hd
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le few
  rw [linear_card, e] at Z
  obtain ⟨K, cK, H⟩ := Z
  refine sure_fewer j h hh ((independent hP K).mono fun p hp w hw tw => ?_)
  obtain ⟨free, only⟩ := H (fun i => flat (p i).1) hp
  obtain ⟨F, hF, pos, zero⟩ := certificate_of _ only
  have sep : ∀ v : Fin (h+j) → ℝ, ∃ Q ∈ fixed (linear G) (2 * (Nat.card G * (d+r))),
      ∀ i, MvPolynomial.eval (flat (p i).1) Q = v i := fun v => by
    obtain ⟨Q, hQ, e⟩ := free v
    exact ⟨Q, ⟨hQ.1.trans (by omega), hQ.2⟩, e⟩
  exact size_le (upper p hw tw hF (fun z _ => pos z) (fun z _ => zero z) (type_ne sep) sep)

theorem upper_sure {m : ℕ} (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (size G (blend G p w) : ℝ≥0∞) ≤ ENNReal.ofReal ((1+ε) * highEnd m (Nat.card G) h) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hr : 1 ≤ r := by omega
  have k0 : 0 < Nat.card G := Nat.card_pos
  obtain ⟨H, hH⟩ := base hr (Nat.factorial_pos r) k0 ((Nat.card G * (r + 1) : ℝ) / ε)
  refine ⟨H, fun h hh P _ hP => ?_⟩
  obtain ⟨h1, big, s0, hs⟩ := hH h hh
  rw [(ends r _ h).2]
  set s := ((r ! : ℝ) * (Nat.card G : ℕ) * h) ^ (1 / (r:ℝ)) with s_def
  obtain ⟨d, d1, few, le⟩ := choose_sure hr k0 h1 s0 hs
  refine (sure_high hr hP.density h1 d1 few).mono fun p hp w hw tw => up (hp w hw tw) ?_
  have := (div_le_iff₀ hε).mp big
  push_cast at le ⊢
  linarith

end FiniteMath.LostBoth
