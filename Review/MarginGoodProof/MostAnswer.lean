module

public import Review.MarginGoodProof.Most

@[expose] public section

/-! # Most separated arrays are good, in the words of the statement file -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

/-- Φ(y, ω), the expectation of e(∑ y_i Y_i) on the event E and ∑ Y_i v_i = ω. -/
def Phi' {M r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (Fin M → Bool) → Prop) (v : Fin M → Grp t)
    (y : Fin M → UnitAddCircle) (ω : Grp t) : ℂ :=
  ∑ x : Fin M → Bool, if E x ∧ ∑ i, (if x i then v i else 0) = ω then
    ((∏ i, (if x i then p else 1 - p) : ℝ) : ℂ) * AddCircle.toCircle (∑ i, if x i then y i else 0) else 0

/-- An array is good: one character bounds the transform at every y and ω. -/
def Good' {M r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (Fin M → Bool) → Prop) (v : Fin M → Grp t) : Prop :=
  ∀ (y : Fin M → UnitAddCircle) (ω : Grp t), ∃ z : Grp t,
    gr t * ‖Phi' p E v y ω‖ ≤ ∏ i, K p (y i + pairing (v i) z) + (M : ℝ) ^ (-10 : ℤ)

lemma good_words {M r : ℕ} {t : Fin r → ℕ} {p : ℝ} {E : (Fin M → Bool) → Prop} {v : Fin M → Grp t}
    (h : Good p E ((M : ℝ) ^ 10)⁻¹ v) : Good' p E v := by
  intro y ω
  obtain ⟨z, hz⟩ := h y ω
  refine ⟨z, ?_⟩
  have e1 : (M : ℝ) ^ (-10 : ℤ) = ((M : ℝ) ^ 10)⁻¹ := by rw [zpow_neg]; rfl
  have e2 : Phi' p E v y ω = transform (law p E v ω) y := by
    unfold Phi' transform law
    refine sum_inst fun x => ?_
    have e3 : (AddCircle.toCircle (∑ i, if x i then y i else 0) : ℂ) = ∏ i, (if x i then e (y i) else 1) := by
      change e _ = _
      rw [e_sum]
      apply prod_congr rfl; intro i _
      split_ifs <;> simp [e_zero]
    have e4 : pick v x = ∑ i, if x i then v i else 0 := rfl
    rw [e3, e4]
    split_ifs
    · rfl
    · simp
  rw [e1, e2]
  exact hz

theorem most_answer {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ ξ₀ > (0 : ℝ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∀ D₀ > (0 : ℝ), ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ θ > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ m M k r : ℕ, m₀ ≤ m → 1 ≤ k → (k : ℝ) ≤ θ * m → r ≤ k → M ≤ m → (1 - θ) * m ≤ M →
        ∀ p, η ≤ p → p ≤ 1 - η → ∀ t : Fin r → ℕ,
          Real.log (gr t) ≤ (1 - δ) * m * Real.binEntropy p →
            ∀ I₁ I₂ I₃ : Finset (Fin M), Disjoint I₁ I₂ → Disjoint I₁ I₃ → Disjoint I₂ I₃ →
              #I₂ = ⌊ξ * m⌋₊ → #I₃ = ⌊ξ * m⌋₊ → #I₁ + #I₂ + #I₃ + (r + 1) = M →
                ∀ v₀ : Fin M → Grp t,
                  (#{v : Fin M → Grp t | (∀ i, i ∉ I₁ → i ∉ I₂ → i ∉ I₃ → v i = v₀ i) ∧
                    Separated I₂ (Q * rho k m) v ∧ ¬ Good' p (window p (4 * ξ * m) I₁) v} : ℝ) ≤
                  Real.exp (-(D₀ * m * rho k m)) * gr t ^ (M - (r + 1)) := by
  obtain ⟨ξ₀, h0, h⟩ := most hη hη1 hδ hδ1
  refine ⟨ξ₀, h0, fun ξ a1 a2 D₀ a3 => ?_⟩
  obtain ⟨Q₀, h⟩ := h ξ a1 a2 D₀ a3
  refine ⟨Q₀, fun Q hQ => ?_⟩
  obtain ⟨θ, t0, m₀, h⟩ := h Q hQ
  refine ⟨θ, t0, m₀, ?_⟩
  intro m M k r b1 b2 b3 b4 b5 b6 p p1 p2 t b7 I₁ I₂ I₃ c1 c2 c3 c4 c5 c6 v₀
  refine le_trans ?_ (h m M k r b1 b2 b3 b4 b5 b6 p p1 p2 t b7 I₁ I₂ I₃ c1 c2 c3 c4 c5 c6 v₀)
  refine Nat.cast_le.2 (card_le_card fun v hv => ?_)
  obtain ⟨u, d1, d2, d3⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨u, d1, d2, fun hg => d3 (good_words hg)⟩

end MarginGood
