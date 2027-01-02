module

public import Review.ExpansionLinkProof.ZerosCount
public import Review.ExpansionLinkProof.ZerosLimit

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkZeros

open Filter Finset Topology
open scoped Classical Matrix

variable {n : ℕ}

/-- The four relative signs of a triple: one is constant and three are mixed. The two pairs of a
matching contribute independent factors. -/
theorem pattern_chances (n : ℕ) (ρ δ : ℝ) :
    (∀ (e : Fin 3 ↪o Fin n) (s t : Bool), probability ρ δ (TripleAt e s t) =
      if s ∧ t then constantTriple ρ δ ^ n else mixedTriple ρ δ ^ n) ∧
    (∀ (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool), probability ρ δ (PairsAt e i s t) =
      (if s then equalPair ρ δ else oppositePair ρ δ)^n *
        (if t then equalPair ρ δ else oppositePair ρ δ)^n) := by
  exact ⟨chance_triple, chance_pairs⟩

#print axioms pattern_chances

/-- The sums over supports, signs and both sides are `T` and `P` exactly. -/
theorem expected_counts (n : ℕ) (ρ δ : ℝ) :
    (∑ e : Fin 3 ↪o Fin n, ∑ s, ∑ t, (probability ρ δ (TripleAt e s t) +
      probability ρ δ fun A => TripleAt e s t Aᵀ)) = T n ρ δ ∧
    (∑ e : Fin 4 ↪o Fin n, ∑ i, ∑ s, ∑ t, (probability ρ δ (PairsAt e i s t) +
      probability ρ δ fun A => PairsAt e i s t Aᵀ)) = P n ρ δ := by
  exact ⟨count_triples n ρ δ, count_pairs n ρ δ⟩

#print axioms expected_counts

/-- The four normalized masses, with `λ = 4, -4, 12, -4`. -/
theorem normalized_masses (ρ δ : ℝ) :
    2 * equalPair ρ δ = 2*ρ^2 + (1-ρ)^2*(1 + 4*δ^2) ∧
    2 * oppositePair ρ δ = 2*ρ^2 + (1-ρ)^2*(1 + (-4)*δ^2) ∧
    2^2 * constantTriple ρ δ = 2^2*ρ^3 + (1-ρ)^3*(1 + 12*δ^2) ∧
    2^2 * mixedTriple ρ δ = 2^2*ρ^3 + (1-ρ)^3*(1 + (-4)*δ^2) := by
  unfold equalPair oppositePair constantTriple mixedTriple
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

#print axioms normalized_masses

/-- The scaled counts in the window. -/
theorem window_counts {ρ δ : ℕ → ℝ} {y t : ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    let q := Real.exp (-y)
    Tendsto (fun n => (4:ℝ)^n * P n (ρ n) (δ n)) atTop (𝓝 (q^4 * Real.cosh (4*t)^2)) ∧
    Tendsto (fun n => (4:ℝ)^n * T n (ρ n) (δ n)) atTop
      (𝓝 (q^3 / 3 * (Real.exp (12*t) + 3 * Real.exp (-4*t)))) := by
  exact ⟨FiniteMath.Boundary.Links.pairs_limit hw ht, FiniteMath.Boundary.Links.triple_limit hw ht⟩

#print axioms window_counts

/-- The whole estimate with one error base, including the two events together. -/
theorem window_errors (L : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ L → ∀ point : Bool,
      |probability ρ δ (Deficient (n := n) point) - (P n ρ δ + T n ρ δ)| ≤ γ^n ∧
      |probability ρ δ (fun A : Board n => Deficient point A ∧ HasPairs A) - P n ρ δ| ≤ γ^n ∧
      |probability ρ δ (fun A : Board n => Deficient point A ∧ HasTriple A) - T n ρ δ| ≤ γ^n ∧
      probability ρ δ (fun A : Board n => Deficient point A ∧ HasPairs A ∧ HasTriple A) ≤ γ^n := by
  exact errors L

#print axioms window_errors

/-- The opening example: zeros with probability `(log n)/n` and otherwise fair signs. The triple
has the limiting share `4/7` and the two pairs have `3/7`. -/
theorem opening_shares (point : Bool) :
    Tendsto (fun n : ℕ =>
      probability (Real.log n / n) 0 (fun A : Board n => Deficient point A ∧ HasTriple A) /
        probability (Real.log n / n) 0 (Deficient (n := n) point)) atTop (𝓝 (4/7)) ∧
    Tendsto (fun n : ℕ =>
      probability (Real.log n / n) 0 (fun A : Board n => Deficient point A ∧ HasPairs A) /
        probability (Real.log n / n) 0 (Deficient (n := n) point)) atTop (𝓝 (3/7)) := by
  exact opening point

#print axioms opening_shares

/-- Without zeros and with fair signs the more numerous kind wins: two pairs occur with
conditional probability tending to one, and a triple with probability tending to zero. -/
theorem fair_shares (point : Bool) :
    Tendsto (fun n : ℕ =>
      probability 0 0 (fun A : Board n => Deficient point A ∧ HasTriple A) /
        probability 0 0 (Deficient (n := n) point)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      probability 0 0 (fun A : Board n => Deficient point A ∧ HasPairs A) /
        probability 0 0 (Deficient (n := n) point)) atTop (𝓝 1) := by
  exact fair point

#print axioms fair_shares

end FiniteMath.Verification.ExpansionLinkZeros
end
