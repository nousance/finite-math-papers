module

public import Review.SymmCatalogueProof.Limits
public import Review.SymmNamingProof.Short
public import Review.SymmNamingProof.Peeling

@[expose] public section

/-! # Theorem 10.1 and the weaker count in `SymmCountMain` -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset FiniteMath.SymmNaming
open scoped Classical

/-- Both theorems, given the two inputs. -/
theorem theorems_of_inputs {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (hP : PeelingInput p)
    (hS : ShortInput p) :
    (∃ (K : ℝ) (𝒞 : ∀ s : ℕ, Finset (Submodule ℚ (Fin s → ℚ))),
      (∀ s : ℕ, 1 ≤ s → NamesAll (𝒞 s) (K*((s:ℝ)^2*omega s)) (K*(s/scaleT s)) (K*(s*omega s))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → NamesAll (𝒞 s) (ε*(s:ℝ)^2) (ε*s) (ε*s)) ∧
    ((∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t*omega t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), t₀ ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ ε*((n:ℝ)*t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → t ≤ n →
      |Real.logb 2 (family n t hollow false).card - lead n t| ≤ ε*(n:ℝ)^2)) := by
  have h := naming_of_inputs hc hP hS
  exact ⟨naming_full h, count_full (rational_count hc (catalogues_of_naming h))⟩

/-- Theorem 10.1. -/
theorem naming_theorem (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ (K : ℝ) (𝒞 : ∀ s : ℕ, Finset (Submodule ℚ (Fin s → ℚ))),
      (∀ s : ℕ, 1 ≤ s → NamesAll (𝒞 s) (K*((s:ℝ)^2*omega s)) (K*(s/scaleT s)) (K*(s*omega s))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → NamesAll (𝒞 s) (ε*(s:ℝ)^2) (ε*s) (ε*s) := by
  obtain ⟨c, hc⟩ := character_bias_sample p Cf hFR
  exact (theorems_of_inputs hc (peeling_input p (Fact.out : p.Prime).two_le) (short_input Cf hFR)).1

/-- Theorem 1.1 with error `O(n t ω_t)`. -/
theorem count_theorem (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    (∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t*omega t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), t₀ ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ ε*((n:ℝ)*t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → t ≤ n →
      |Real.logb 2 (family n t hollow false).card - lead n t| ≤ ε*(n:ℝ)^2) := by
  obtain ⟨c, hc⟩ := character_bias_sample p Cf hFR
  exact (theorems_of_inputs hc (peeling_input p (Fact.out : p.Prime).two_le) (short_input Cf hFR)).2

end FiniteMath.SymmCount
