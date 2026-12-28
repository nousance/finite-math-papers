module

public import Review.CubeSectionExtraProof.StepThree
public import Review.CubeSectionExtraProof.StepLists

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.CubeSectionSteps

open Finset Module
open scoped Classical

variable {n : ℕ}

/-- A section with `a` points and dimension `k` gives a space of dimension `k + 1` with `2a` sign
vectors. -/
theorem section_signs {k a : ℕ} (h : a ∈ sizes k) :
    ∃ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)), finrank ℝ U = k + 1 ∧ (signs U).ncard = 2 * a := by
  exact section_space h

#print axioms section_signs

/-- Above five eighths there are only the free and the balanced case, with `p₀ = 1` and
`p₀ = 3/4`. -/
theorem core (W : Submodule ℝ (Fin n → ℝ)) (h : 5 * 2^finrank ℝ W < 8 * (signs W).ncard) :
    ((signs W).ncard = 2^finrank ℝ W ∧ ∃ T, Free W T) ∨
    (4 * (signs W).ncard = 3 * 2^finrank ℝ W ∧ ∃ T z, Balanced W T z) := by
  exact core_cases h

#print axioms core

/-- The equation for `2a`, and the symmetry of `N`. -/
theorem fibres {U W : Submodule ℝ (Fin n → ℝ)} (h : W ≤ U) :
    (signs U).ncard = (signs W).ncard + ∑ᶠ d ∈ images U W \ {0}, number U W d ∧
    ∀ d, number U W (-d) = number U W d := by
  exact ⟨fibre_sum h,number_neg⟩

#print axioms fibres

/-- In the free case `N(d) = 2^(m-F)`, where `F` of the `m` sets of tied coordinates are forced. -/
theorem fibre_size_free {U W : Submodule ℝ (Fin n → ℝ)} (h : W ≤ U) {T : Finset (Fin n)}
    (hT : Free W T) {d : Quo U W} (hd : d ∈ images U W) :
    #{i ∈ T | Forced U W d i} ≤ finrank ℝ W ∧
    number U W d = 2^(finrank ℝ W - #{i ∈ T | Forced U W d i}) := by
  exact free_number h hT hd

#print axioms fibre_size_free

/-- In the balanced case `N(d) = R * 2^(m-3-F)` with `R ∈ {1, 2, 3, 4, 6}`, where `F` of the
`m - 3` sets other than those of the four coordinates `z` are forced. -/
theorem fibre_size_balanced {U W : Submodule ℝ (Fin n → ℝ)} (h : W ≤ U) {T : Finset (Fin n)}
    {z : Fin 4 → Fin n} (hT : Balanced W T z) {d : Quo U W} (hd : d ∈ images U W) :
    3 ≤ finrank ℝ W ∧ #(T \ univ.image z) = finrank ℝ W - 3 ∧
    #{i ∈ T \ univ.image z | Forced U W d i} ≤ finrank ℝ W - 3 ∧
    ∃ R ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      number U W d = R * 2^(finrank ℝ W - 3 - #{i ∈ T \ univ.image z | Forced U W d i}) := by
  exact ⟨hT.rest.1,hT.rest.2,balanced_number h hT hd⟩

#print axioms fibre_size_balanced

/-- Up to sign there is at most one nonzero image. -/
theorem one_direction {U W : Submodule ℝ (Fin n → ℝ)} (h : CutOut U W)
    (hd : finrank ℝ U = finrank ℝ W + 1) : ∃ d, images U W ⊆ {0, d, -d} := by
  exact one_image h hd

#print axioms one_direction

/-- The size is `p₀ * 2^(k-1)` or belongs to one of the two lists. -/
theorem linear_list {k a : ℕ} {U W : Submodule ℝ (Fin n → ℝ)} (h : CutOut U W)
    (hU : finrank ℝ U = k + 1) (hW : finrank ℝ W = k) (ha : (signs U).ncard = 2 * a)
    (dense : 5 * 2^k < 8 * (signs W).ncard) :
    ((∃ T, Free W T) ∧ 1 ≤ k ∧ (a = 2^(k-1) ∨ a ∈ freeList k)) ∨
    ((∃ T z, Balanced W T z) ∧ 3 ≤ k ∧ (a = 3 * 2^(k-3) ∨ a ∈ balancedList k)) := by
  exact linear_shape h hU hW ha dense

#print axioms linear_list

/-- For `α > 5/16` all but boundedly many sizes belong to the lists, and the second list needs
`α ≤ 3/8`. -/
theorem linear_sizes {α : ℝ} (h : 5/16 < α) : ∃ C, ∀ k ≥ 3, ∃ E : Finset ℕ, #E ≤ C ∧
    ∀ a ∈ sizes k, α * 2^k ≤ a → a ∈ E ∨ a ∈ freeList k ∨ (α ≤ 3/8 ∧ a ∈ balancedList k) := by
  exact linear_all h

#print axioms linear_sizes

/-- The first list consists of the counts of stars with isolated vertices. -/
theorem star_count {k F : ℕ} (h₁ : 1 ≤ F) (h₂ : F ≤ k) :
    independentSets (star k F) = 2^(k-1) + 2^(k-F) := by
  exact star_sets h₁ h₂

#print axioms star_count

/-- The second list consists of the numbers `3 * 2^(k-3) + 2^e` and `3 * 2^(k-3) + 3 * 2^e` with
`e ≤ k - 3` and at most three others. -/
theorem balanced_forms {k : ℕ} (hk : 3 ≤ k) :
    (∀ a ∈ balancedList k, ∃ e, a = 3 * 2^(k-3) + 2^e ∨ a = 3 * 2^(k-3) + 3 * 2^e) ∧
    (∀ e ≤ k - 3, 3 * 2^(k-3) + 2^e ∈ balancedList k ∧ 3 * 2^(k-3) + 3 * 2^e ∈ balancedList k) ∧
    #{a ∈ balancedList k | ¬∃ e ≤ k - 3, a = 3 * 2^(k-3) + 2^e ∨ a = 3 * 2^(k-3) + 3 * 2^e} ≤ 3 := by
  exact forms hk

#print axioms balanced_forms

/-- Those with `e ≤ k - 3` are counts of graphs with one edge next to a star. -/
theorem edge_count {k e : ℕ} (hk : 3 ≤ k) (he : e ≤ k - 3) :
    independentSets (edgeGraph k e false) = 3 * 2^(k-3) + 3 * 2^e ∧
    independentSets (edgeGraph k e true) = 3 * 2^(k-3) + 2^e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact edge_sets (by omega)

#print axioms edge_count

/-- The first list has `k` elements, the second has `2k - 1`, and at most three are common. All are
at least `α * 2^k` in the respective ranges of `α`. -/
theorem list_counts {k : ℕ} (hk : 3 ≤ k) :
    #(freeList k) = k ∧ #(balancedList k) = 2 * k - 1 ∧ #(freeList k ∩ balancedList k) ≤ 3 ∧
    (∀ α : ℝ, α ≤ 1/2 → ∀ a ∈ freeList k, α * 2^k ≤ a) ∧
    (∀ α : ℝ, α ≤ 3/8 → ∀ a ∈ balancedList k, α * 2^k ≤ a) ∧
    (freeList k : Set ℕ) ⊆ graphs k ∧ ((balancedList k : Set ℕ) \ graphs k).ncard ≤ 3 := by
  exact counts hk

#print axioms list_counts

/-- For `α > 1/8` all but `O(k²)` sizes have a space `W` of codimension two with `p₀ ≥ 4α`, three
nonzero classes, and `Δ` and `Λ` as described by `Directions`. This holds for every space `U` that
has twice as many sign vectors. For `α > 1/4` the exceptions contain all sizes. -/
theorem three {α : ℝ} (lo : 1/8 < α) : ∃ C, ∀ k ≥ 1, ∃ E : Finset ℕ,
    #E ≤ C * k^2 ∧ ∀ a ∈ sizes k, α * 2^k ≤ a → a ∉ E →
    ∀ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)), finrank ℝ U = k + 1 → (signs U).ncard = 2 * a →
    ∃ W, CutOut U W ∧ finrank ℝ W + 1 = k ∧ 4 * α * 2^(k-1) ≤ (signs W).ncard ∧
      {c ∈ classOf U W '' images U W | c.Nonempty}.ncard = 3 ∧
      ∃ x y d₁ d₂ d₃, Directions U W x y d₁ d₂ d₃ := by
  exact three_directions lo

#print axioms three

/-- A set that is forced at one of the three points is forced at another. So each of the three
numbers of forced sets is at most the sum of the other two. -/
theorem triangle {U W : Submodule ℝ (Fin n → ℝ)} {x y : Dual ℝ (Quo U W)} {d₁ d₂ d₃ : Quo U W}
    (h : Directions U W x y d₁ d₂ d₃) (T : Finset (Fin n)) :
    #{i ∈ T | Forced U W d₁ i} ≤ #{i ∈ T | Forced U W d₂ i} + #{i ∈ T | Forced U W d₃ i} ∧
    #{i ∈ T | Forced U W d₂ i} ≤ #{i ∈ T | Forced U W d₁ i} + #{i ∈ T | Forced U W d₃ i} ∧
    #{i ∈ T | Forced U W d₃ i} ≤ #{i ∈ T | Forced U W d₁ i} + #{i ∈ T | Forced U W d₂ i} := by
  exact h.triangle T

#print axioms triangle

/-- The sizes with three directions and `p₀ > 5/8`, in the free and in the balanced case. -/
theorem cubic_list {k a : ℕ} {U W : Submodule ℝ (Fin n → ℝ)} (h : CutOut U W)
    (hW : finrank ℝ W + 1 = k) (ha : (signs U).ncard = 2 * a)
    (dense : 5 * 2^(k-1) < 8 * (signs W).ncard)
    {x y : Dual ℝ (Quo U W)} {d₁ d₂ d₃ : Quo U W} (hd : Directions U W x y d₁ d₂ d₃) :
    (∃ T, Free W T ∧ 2 ≤ k ∧ a = 2^(k-2) + 2^(k-1-#{i ∈ T | Forced U W d₁ i}) +
      2^(k-1-#{i ∈ T | Forced U W d₂ i}) + 2^(k-1-#{i ∈ T | Forced U W d₃ i})) ∨
    (∃ T z, Balanced W T z ∧ 4 ≤ k ∧ ∃ R₁ ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ∃ R₂ ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∃ R₃ ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      a = 3 * 2^(k-4) + R₁ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₁ i}) +
        R₂ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₂ i}) +
        R₃ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₃ i})) := by
  exact hd.sizes h hW ha dense

#print axioms cubic_list

end FiniteMath.Verification.CubeSectionSteps
end
