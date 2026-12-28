module

public import Review.ExpansionProof.Model

@[expose] public section

/-! # Metric separation of modular annihilators -/

noncomputable section
namespace FiniteMath.Boundary

variable {m l : ℕ}

/-- The separation requirement excludes orders one and two. It is
deterministic and does not include a full-rank assumption. -/
def metricGood (c₂ c₃ : ℝ) (A : ZMatrix m l) : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → (q : ℝ) ≤ Real.exp (c₂ * m) →
    ∀ v : Fin m → ℤ, primitive q v → kills q v A → c₃ * m ≤ energy q v

/-- The exceptional event is restricted to matrices of full row rank. -/
def metricBad (c₂ c₃ : ℝ) (x : Sample m l) : Prop :=
  full (mat x) ∧ ¬ metricGood c₂ c₃ (mat x)

theorem metricGood.mono {c₂ c₃ d₂ d₃ : ℝ} {A : ZMatrix m l}
    (h : metricGood c₂ c₃ A) (h₂ : d₂ ≤ c₂) (h₃ : d₃ ≤ c₃) :
    metricGood d₂ d₃ A := by
  intro q _ hq hbound v hv hk
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact (mul_le_mul_of_nonneg_right h₃ hm).trans
    (h q hq (hbound.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ hm))) v hv hk)

theorem metricBad.mono {c₂ c₃ d₂ d₃ : ℝ} {x : Sample m l}
    (h : metricBad d₂ d₃ x) (h₂ : d₂ ≤ c₂) (h₃ : d₃ ≤ c₃) :
    metricBad c₂ c₃ x :=
  ⟨h.1, fun hg => h.2 (hg.mono h₂ h₃)⟩

theorem metricBad_iff (c₂ c₃ : ℝ) (x : Sample m l) :
    metricBad c₂ c₃ x ↔ full (mat x) ∧ ∃ (q : ℕ) (_ : NeZero q),
      3 ≤ q ∧ (q : ℝ) ≤ Real.exp (c₂ * m) ∧ ∃ v : Fin m → ℤ,
      primitive q v ∧ kills q v (mat x) ∧ energy q v < c₃ * m := by
  unfold metricBad metricGood
  push Not
  rfl

end FiniteMath.Boundary
end
