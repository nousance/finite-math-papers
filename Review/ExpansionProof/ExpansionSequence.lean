module

public import Review.ExpansionProof.ExpansionStatement

@[expose] public section

/-! # The expansion for laws indexed by the number of columns -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Filter Topology
open scoped Classical

/-- The sequence form of both formulas in Theorem 2. Here the index n is
the number of columns, including in the law, the bias bound and the final
exponential errors. -/
theorem finite_expansion_sequence (hexp : FiniteExpansion) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) (D : Bool) (ρ δ : ℕ → ℝ) (hr : ∀ n, 0 ≤ ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hδ : BddAbove (Set.range fun n : ℕ => (n:ℝ) * δ n ^ 2))
    (hD : D = true ∨ ∀ n, ρ n = 0) :
    let B := (1/2:ℝ)^(a+b-1)
    ∃ θ : ℝ, 0 < θ ∧ θ < B ∧ ∀ᶠ n : ℕ in atTop,
      let t := n-b
      let m := t+a
      let P := prob (m := m) (l := n) (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
      let Z₀ := sides D B m n a b (ρ n) (δ n)
      let Z₁ := sides D B m n (a+1) (b+1) (ρ n) (δ n)
      |P (fun x => (realMat x).rank ≤ t) - Z₀| ≤ θ^n ∧
        |P (fun x => (realMat x).rank = t) - (Z₀ - Z₁)| ≤ θ^n := by
  obtain ⟨T, hT⟩ := hδ
  obtain ⟨θ, ε, hθ, hθB, hε, he⟩ := hexp a b ha hb T D
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨θ, hθ, hθB, ?_⟩
  filter_upwards [eventually_ge_atTop (N+b), hρ.eventually_le_const hε] with n hn hnε
  have hd : ((n-b:ℕ):ℝ) * δ n ^ 2 ≤ T := by
    refine le_trans ?_ (hT (Set.mem_range_self n))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n b)) (sq_nonneg _)
  have hf := hN (n-b) (by omega) (ρ n) (δ n) (hr n) hnε hd (hD.imp_right fun h => h n)
  unfold formulas at hf
  dsimp only at hf
  rw [Nat.sub_add_cancel (by omega : b ≤ n)] at hf
  exact hf

end FiniteMath.Boundary.Expansion
end
