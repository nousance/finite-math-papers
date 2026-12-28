module

public import Review.ExpansionProof.SixthSum

@[expose] public section

/-! # From the finite rank expansion to the fair corank-two probabilities -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Filter

/-- Square matrices of fair signs with corank at least two. -/
def tail (n : ℕ) : ℝ :=
  prob 0 (1/2) (1/2) (fun x : Sample n n => (realMat x).rank + 2 ≤ n)

/-- Square matrices of fair signs with corank exactly two. -/
def point (n : ℕ) : ℝ :=
  prob 0 (1/2) (1/2) (fun x : Sample n n => (realMat x).rank + 2 = n)

/-- Both rank events share a single strictly smaller exponential base. -/
def CorankTwo : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1/8 ∧ ∀ᶠ n : ℕ in atTop,
    |tail n - sixTerms n 1| ≤ θ ^ n ∧ |point n - sixTerms n 0| ≤ θ ^ n

theorem Counts.bounds (h : Counts) {t : ℕ} {θ : ℝ} (hf : formulas false 2 2 t 0 0 θ) :
    |tail (t+2) - sixTerms (t+2) 1| ≤ θ ^ (t+2) ∧
      |point (t+2) - sixTerms (t+2) 0| ≤ θ ^ (t+2) := by
  have hB : (1/2 : ℝ) ^ (2 + 2 - 1 : ℕ) = 1/8 := by norm_num
  have hp : pos 0 0 = 1/2 := by norm_num [pos]
  have hn : neg 0 0 = 1/2 := by norm_num [neg]
  unfold formulas at hf
  dsimp only at hf
  rw [hB, hp, hn, h.sides_point, h.sides_tail] at hf
  simpa only [tail, point, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff] using hf

theorem Counts.corank_two (h : Counts) (hexp : FiniteExpansion) : CorankTwo := by
  obtain ⟨θ, ρ₀, hθ, hθ', hρ, he⟩ :=
    hexp 2 2 (by decide) (by decide) 0 false
  refine ⟨θ, hθ, by norm_num at hθ'; exact hθ', ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp he
  refine eventually_atTop.mpr ⟨t₀ + 2, fun n hn => ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + 2 := ⟨n - 2, by omega, by omega⟩
  exact h.bounds (ht₀ t ht 0 0 le_rfl hρ.le (by simp) (Or.inr rfl))

end FiniteMath.Boundary.Expansion.Sixth
end
