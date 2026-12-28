module

public import Review.CubeSectionLanguageProof.PowerSums
public import Review.CubeSectionLanguageProof.NecessaryCount
public import Review.CubeSectionLanguageProof.AsFormulas
public import Review.CubeSectionLanguageProof.Sorting

@[expose] public section

/-! # Counts of formulas over a constraint language: the proofs

The definitions are those of `Challenge.lean`, in `CubeSectionLanguageProof/LangStatement.lean`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages

open Finset Filter Real Matrix
open scoped Classical Topology

/-- Lemma 11.1, first sentence: systems of tests give the sizes of sections and zero, and clauses with
one or two literals lie between graphs and tests. -/
theorem as_formulas (k : ℕ) (hk : 1 ≤ k) :
    counts tests k = linearSizes k ∪ {0} ∧
    graphs k ⊆ counts clauses2 k ∧ counts clauses2 k ⊆ counts tests k := Lang.as_formulas_proof k hk

#print axioms as_formulas

/-- Lemma 11.1, second sentence: the number of independent sets of a graph is the count of the formula
with the clause `¬x_u ∨ ¬x_v` for each edge `uv`. The list `e` contains every edge, in one of its two
directions or in both, and nothing else. -/
theorem graph_formula {k m : ℕ} (G : SimpleGraph (Fin k)) (e : Fin m → Fin k × Fin k)
    (he : ∀ u v, G.Adj u v ↔ ∃ j, e j = (u, v) ∨ e j = (v, u)) :
    {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard = #(edgeFormula e).solutions := Lang.graph_formula_proof G e he

#print axioms graph_formula

/-- The remarks before Theorem 1.5: `𝒮` is the set of densities of the tests, and the densities of `𝒦₂`
lie between `𝒢 ∪ {0}` and `𝒮`. -/
theorem language_densities :
    densities tests = sectionDensities ∧
    graphDensities ∪ {0} ⊆ densities clauses2 ∧ densities clauses2 ⊆ sectionDensities := Lang.language_densities_proof

#print axioms language_densities

/-- Lemma 11.2: under (CA), a restriction of a minor of a relation of `L` that is not full contains at
most `3/4` of the assignments of its free coordinates, of which there are `s - #B`. -/
theorem ratio (L : Set Relation) (hL : CA L) {R : Relation} (hR : R ∈ L) {s : ℕ}
    (p : Fin R.arity → Fin s) (hp : Function.Surjective p) (B : Finset (Fin s)) (β : B → ZMod 2)
    (h : restrict (minor R p) B β ≠ Set.univ) :
    ((restrict (minor R p) B β).ncard : ℝ) ≤ 3/4 * 2^(s - #B) := by
  have _ := hp
  exact Lang.ratio_minor hL hR p B β h

#print axioms ratio

/-- Theorem 11.3: under (CA), if the relations that are not affine have arity at most `r`, a formula
with at least `α 2^k` solutions has at most `r t` controls, and for every assignment `γ` the number of
solutions that agree with `γ` on the controls is zero or a power of two. -/
theorem power_sums (L : Set Relation) (hL : CA L) (r : ℕ)
    (hr : ∀ R ∈ L, ¬ IsAffine R.tuples → R.arity ≤ r) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    {k : ℕ} (φ : Formula k) (hφ : ∀ j, φ.rel j ∈ L) (hc : α * 2^k ≤ #φ.solutions) :
    ∃ E : Finset (Fin k), #E ≤ r * steps α ∧ ∀ γ : Fin k → ZMod 2,
      #{x ∈ φ.solutions | ∀ i ∈ E, x i = γ i} = 0 ∨
      ∃ e : ℕ, #{x ∈ φ.solutions | ∀ i ∈ E, x i = γ i} = 2^e := by
  have _ := h1
  exact Lang.controls hL r hr h0 hφ hc

#print axioms power_sums

/-- Theorem 11.3, the counts: each count at least `α 2^k` is a sum of at most `2^(r t)` powers of two. -/
theorem power_sums_counts (L : Set Relation) (hL : CA L) (r : ℕ)
    (hr : ∀ R ∈ L, ¬ IsAffine R.tuples → R.arity ≤ r) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (k : ℕ) :
    ∀ c ∈ counts L k, α * 2^k ≤ c → IsPowerSum (2^(r * steps α)) c := by
  have _ := h1
  exact Lang.power_counts hL r hr h0 k

#print axioms power_sums_counts

/-- Lemma 11.4: a set of assignments of `s ≥ 2` variables that is not affine, although it becomes affine
when any one coordinate is fixed to any value, has exactly three elements. -/
theorem three_points {s : ℕ} (hs : 2 ≤ s) (Q : Set (Fin s → ZMod 2)) (hQ : ¬ IsAffine Q)
    (h : ∀ (i : Fin s) (β : ({i} : Finset (Fin s)) → ZMod 2), IsAffine (restrict Q {i} β)) :
    Q.ncard = 3 := by
  have _ := hs
  exact Lang.three_points_proof Q hQ h

#print axioms three_points

/-- Theorem 11.5: without (CA), for some `b ≥ 1` the counts on `k + b` variables in `[2^k, 2^(k+b)]`
outgrow every power of `k`. If the arity is at most `r`, then `b ≤ r - 2`. -/
theorem necessary (L : Set Relation) (h : ¬ CA L) :
    ∃ b, 1 ≤ b ∧ (∀ r, (∀ R ∈ L, R.arity ≤ r) → b ≤ r - 2) ∧
      ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
        ∀ᶠ k in atTop, c * k^D ≤ (counts L (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := Lang.necessary_proof L h

#print axioms necessary

/-- Theorem 1.4, first item: for arity at most `r` the densities contain no infinite increasing
sequence, and `|N_L(k)| = o(2^k)`. -/
theorem sorting_one (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) :
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ densities L) ∧
    Tendsto (fun k : ℕ => ((counts L k).ncard : ℝ) / 2^k) atTop (𝓝 0) := Lang.sorting_one_proof L r hr

#print axioms sorting_one

/-- Theorem 1.4, second item: for arity at most `r`, (CA) holds exactly when every count at least
`α 2^k` is a sum of at most `2^(r t)` powers of two, and exactly when the counts at least `α 2^k`
are polynomially many in `k`, for every `α`. -/
theorem sorting_two (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) :
    (CA L ↔ ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ a ∈ counts L k, α * 2^k ≤ a →
      IsPowerSum (2^(r * steps α)) a) ∧
    (CA L ↔ ∀ α : ℝ, 0 < α → ∃ C e : ℕ, ∀ k,
      {a ∈ counts L k | α * 2^k ≤ a}.ncard ≤ C * (k+1)^e) := Lang.sorting_two_proof L r hr

#print axioms sorting_two

/-- Theorem 1.4, third item: if (CA) fails for arity at most `r`, then `r ≥ 3`, and for some
`1 ≤ b ≤ r - 2` the counts on `k + b` variables in `[2^k, 2^(k+b)]` outgrow every power of `k`. -/
theorem sorting_three (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) (h : ¬ CA L) :
    3 ≤ r ∧ ∃ b, 1 ≤ b ∧ b ≤ r - 2 ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts L (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := by
  obtain ⟨b, h1, h2, h3⟩ := Lang.necessary_proof L h
  have := h2 r hr
  exact ⟨by omega, b, h1, h2 r hr, h3⟩

#print axioms sorting_three

end FiniteMath.Verification.CubeSectionLanguages
