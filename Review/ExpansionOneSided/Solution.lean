module

public import Review.ExpansionProof.OneReview
public import Review.ExpansionProof.OneRatio

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Rectangles

open Filter Module Finset Topology
open scoped Classical
open FiniteSum

/-- Fix the requested accuracy before the shape, rank and law. The column
defect can grow without bound. All ranks here are real ranks. -/
theorem uniform_row_expansion :
    ∀ θ : ℝ, 0 < θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ T : ℝ, ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧ ε ≤ 1 ∧
          ∀ᶠ n : ℕ in atTop, ∀ m t : ℕ, t < m → t < n → (1/2:ℝ)^(n-t) < θ →
            ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
              let Z₀ := Z m (m-t) n ρ δ
              let Z₁ := Z m (m-t+1) n ρ δ
              |rankProbability m n ρ δ (fun r => r ≤ t) - Z₀| ≤ γ^n ∧
              |rankProbability m n ρ δ (fun r => r = t) - (Z₀-Z₁)| ≤ γ^n := by
  intro θ hθ D
  refine ⟨_, represents_Z D θ, ?_⟩
  intro T
  obtain ⟨γ, ε, hγ, hγθ, hε, hε', h⟩ := OneSide.uniform_rows D T hθ
  refine ⟨γ, ε, hγ, hγθ, hε, hε', ?_⟩
  filter_upwards [h] with n hn m t hm ht hcut ρ δ hρ hρε hδ hD
  dsimp only
  rw [probability_eq, probability_eq]
  exact hn ρ δ hρ hρε hδ hD _ le_rfl m t hm ht hcut

#print axioms uniform_row_expansion

/-- For every fixed pair of offsets, every positive row cutoff at or
below the column scale, and every admissible sequence of laws, both
signed errors eventually have positive sign and exactly that root limit.
Their relative difference is exponentially small. -/
theorem sharp_row_boundary :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ θ : ℝ, 0 < θ → θ ≤ (1/2:ℝ)^b → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ (T : ℝ) (ρ δ : ℕ → ℝ), Tendsto ρ atTop (𝓝 0) →
          (∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ((t+b:ℕ):ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) →
          let X := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r ≤ t) -
            Z (t+a) a (t+b) (ρ t) (δ t)
          let Y := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r = t) -
            (Z (t+a) a (t+b) (ρ t) (δ t) - Z (t+a) (a+1) (t+b) (ρ t) (δ t))
          let rate := fun f : ℕ → ℝ => (∀ᶠ t : ℕ in atTop, 0 < f t) ∧
            Tendsto (fun t : ℕ => (f t) ^ (((t+b:ℕ):ℝ)⁻¹)) atTop (𝓝 ((1/2:ℝ)^b))
          rate X ∧ rate Y ∧
            ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ᶠ t : ℕ in atTop, |X t - Y t| ≤ τ^(t+b) * X t := by
  intro a b ha hb θ hθ hq D
  refine ⟨_, represents_Z D θ, ?_⟩
  intro T ρ δ hr hl
  have hw : ∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ (t:ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0) := by
    filter_upwards [hl] with t ht
    exact ⟨ht.1, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right t b))
      (sq_nonneg _)).trans ht.2.1, ht.2.2⟩
  have h := OneSide.sharp ha hb hθ hq hr hw
  have hx (t : ℕ) := (OneSide.residual_eq D θ a b t (ρ t) (δ t)).1
  have hy (t : ℕ) := (OneSide.residual_eq D θ a b t (ρ t) (δ t)).2
  simp only [OneSide.positiveRate, hx, hy] at h
  simp only [probability_eq]
  exact h

#print axioms sharp_row_boundary

/-- When the cutoff also includes the next column scale, the relative
difference of the signed errors has exact exponential base one half. -/
theorem relative_scale :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ θ : ℝ, 0 < θ → θ ≤ (1/2:ℝ)^(b+1) → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ (T : ℝ) (ρ δ : ℕ → ℝ), Tendsto ρ atTop (𝓝 0) →
          (∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ((t+b:ℕ):ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) →
          let X := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r ≤ t) -
            Z (t+a) a (t+b) (ρ t) (δ t)
          let Y := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r = t) -
            (Z (t+a) a (t+b) (ρ t) (δ t) - Z (t+a) (a+1) (t+b) (ρ t) (δ t))
          (∀ᶠ t : ℕ in atTop, 0 < Y t ∧ Y t < X t) ∧
            Tendsto (fun t : ℕ => (1 - Y t / X t)^(((t+b:ℕ):ℝ)⁻¹)) atTop (𝓝 (1/2:ℝ)) := by
  intro a b ha hb θ hθ hq D
  refine ⟨_, represents_Z D θ, ?_⟩
  intro T ρ δ hr hl
  have h := OneSide.ratio_limit ha hb hθ hq hr hl
  have hx (t : ℕ) := (OneSide.residual_eq D θ a b t (ρ t) (δ t)).1
  have hy (t : ℕ) := (OneSide.residual_eq D θ a b t (ρ t) (δ t)).2
  simp only [hx, hy] at h
  simp only [probability_eq]
  exact h

#print axioms relative_scale

/-- One finite support cap, independent of the rank and both dimensions.
The inner sums use only spaces active on all of their own labels. -/
theorem row_templates :
    ∀ θ : ℝ, 0 < θ → ∃ S : ℕ, ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ k : ℕ, ∃ (L : (s : ℕ) → Finset (Space s)) (w : (s : ℕ) → Space s → ℝ),
          (∀ s, WeightedList D θ k (L s) (w s)) ∧
          ∀ (m n : ℕ) (ρ δ : ℝ), Z m k n ρ δ =
            ∑ s ∈ range (S+1), (m.choose s : ℝ) *
              ∑ V ∈ L s with activeLabels V = univ, w s V * mass ρ δ V ^ n := by
  intro θ hθ
  obtain ⟨S, hS⟩ := OneSide.Z_placements hθ
  refine ⟨S, fun D => ⟨_, represents_Z D θ, ?_⟩⟩
  intro k
  choose L w hl using fun s => (represents_Z D θ s k).1
  refine ⟨L, w, hl, ?_⟩
  intro m n ρ δ
  rw [hS D m k n ρ (pos ρ δ) (neg ρ δ) (pos_neg_sum _ _)]
  refine sum_congr rfl fun s _ => congrArg ((m.choose s:ℝ) * ·) ?_
  rw [sum_filter, sum_filter, reindex (hl s).1]
  refine sum_congr rfl fun i _ => ?_
  have he : w s (Expansion.space i) = Expansion.w i := congrFun (weights_eq (hl s)) i
  rw [he, mass_eq]
  rfl

#print axioms row_templates

end FiniteMath.Boundary.Verification.Rectangles
end
