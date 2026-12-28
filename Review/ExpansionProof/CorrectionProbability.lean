module

public import Review.ExpansionProof.CorrectionSum
public import Review.ExpansionProof.ExpansionCutoff

@[expose] public section

/-! # Corollary 13 for the rank probabilities

The size parameter n counts columns. The matrix has n - j rows. The strict
terms are subtracted with their actual law, as in §16. The ternary alphabet
continues to determine closure even at zero mass for zero.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Filter Topology

variable {d j t : ℕ} {ρ δ θ : ℝ}

/-- Tail probability after subtracting all strictly larger masses. -/
def tailR (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  prob ρ (pos ρ δ) (neg ρ δ)
    (fun x : Sample (n-j) n => (realMat x).rank + d ≤ n-j) -
    strictTerms d j (n-j) n ρ δ

/-- Point probability after the same subtraction. -/
def pointR (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  prob ρ (pos ρ δ) (neg ρ δ)
    (fun x : Sample (n-j) n => (realMat x).rank + d = n-j) -
    strictTerms d j (n-j) n ρ δ

def estimate (d j n : ℕ) (ρ δ θ : ℝ) : Prop :=
  |tailR d j n ρ δ - correction d j (n-j) n ρ δ 1| ≤ θ ^ n ∧
  |pointR d j n ρ δ - correction d j (n-j) n ρ δ 0| ≤ θ ^ n

theorem estimate_of_formula (h : formulasAt true (cutoff d) d (d+j) t ρ δ θ) :
    estimate d j (t+(d+j)) ρ δ θ := by
  have hmn : t+d+j = t+(d+j) := by omega
  unfold formulasAt at h
  dsimp only at h
  rw [sides_point hmn, sides_tail hmn] at h
  unfold estimate tailR pointR
  rw [show t + (d+j) - j = t+d by omega]
  simpa only [Nat.add_le_add_iff_right, Nat.add_right_cancel_iff, sub_sub] using h

/-- Uniform version of Corollary 13. One strict base works for both events
and all sufficiently small zero masses under the given bias cap. -/
theorem corollary_thirteen (hexp : FiniteExpansion) (hd : 0 < d) (hj : 2 ≤ d+j)
    (T : ℝ) :
    ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < ρ₀ ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
        estimate d j n ρ δ θ := by
  obtain ⟨θ, ρ₀, hθ, hθ', hρ, he⟩ :=
    raised_cutoff hexp d (d+j) (d+1) hd (by omega) (by omega) T true
  refine ⟨θ, ρ₀, hθ, hθ', hρ, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp he
  refine eventually_atTop.mpr ⟨t₀ + (d+j), fun n hn => ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + (d+j) := ⟨n - (d+j), by omega, by omega⟩
  intro ρ δ hρ₀ hρ₁ hδ
  have hb : (t:ℝ) * δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right t (d+j))) (sq_nonneg δ)).trans hδ
  exact estimate_of_formula (ht₀ t ht ρ δ hρ₀ hρ₁ hb (Or.inl rfl))

/-- The paper's varying-law form, including sequences with infinitely many
zero-free terms. -/
theorem sequence (hexp : FiniteExpansion) (hd : 0 < d) (hj : 2 ≤ d+j)
    {ρ δ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hb : ∃ T : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) * (δ n)^2 ≤ T) :
    ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop, estimate d j n (ρ n) (δ n) θ := by
  obtain ⟨T, hT⟩ := hb
  obtain ⟨θ, ρ₀, hθ, hθ', hρ₀, he⟩ := corollary_thirteen hexp hd hj T
  refine ⟨θ, hθ, hθ', ?_⟩
  filter_upwards [he, hn, hρ.eventually (ge_mem_nhds hρ₀), hT] with n h h₀ h₁ hδ
  exact h _ _ h₀ h₁ hδ

end FiniteMath.Boundary.Expansion.Correction
end
