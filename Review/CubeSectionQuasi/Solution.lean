module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.CubeSectionExtraProof.GraphFamily
public import Review.CubeSectionExtraProof.Leading

@[expose] public section

/-! # The numbers of dense sections of the cube are eventually quasi-polynomials

For fixed `α` the theorems count the integers at least `α * 2^k` that occur as
`|V ∩ {0,1}^n|` for real linear `V` of dimension `k`, and those that occur as numbers of
independent sets of graphs on `k` vertices. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionQuasi

open Filter Module Polynomial

/-- Sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- Numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- The members of a set of sizes that are at least `α * 2^k`. -/
def tail (S : ℕ → Set ℕ) (k : ℕ) (α : ℝ) : Set ℕ := {q ∈ S k | α * 2^k ≤ (q:ℝ)}

/-- For large `k` the value `g k` is given by one polynomial on each residue class modulo
`P`. All these polynomials have degree `e` and the same positive leading coefficient. -/
def QuasiPolynomial (e : ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∃ (f : ℕ → ℚ[X]) (c : ℚ), 0 < c ∧
    (∀ r < P, (f r).natDegree = e ∧ (f r).leadingCoeff = c) ∧
    ∀ᶠ k : ℕ in atTop, (g k : ℚ) = (f (k % P)).eval (k:ℚ)

variable {d : ℕ} {α : ℝ}

private theorem result {e : ℕ} {g : ℕ → ℕ} (h : _root_.CubeSections.Quasi.IsQuasi fun k => (g k : ℚ))
    (ho : _root_.CubeSections.HasOrder e g) (mono : Monotone g) : QuasiPolynomial e g := by
  obtain ⟨P,hP,f,hf⟩ := h
  obtain ⟨C,_,hC⟩ := ho
  obtain ⟨h1,h2⟩ := _root_.CubeSections.Quasi.same_leading hP hf hC mono
  exact ⟨P,hP,f,_,(h1 0 hP).2,fun r hr => ⟨(h1 r hr).1,h2 r hr 0 hP⟩,hf⟩

private theorem graphs_eq (k : ℕ) : graphs k = (_root_.CliqueCounts.spectrum k : Set ℕ) := by
  have key (G : SimpleGraph (Fin k)) : (_root_.CubeSections.Quasi.indep G).card =
      {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext S
    simp [_root_.CubeSections.Quasi.indep]
  ext q
  constructor
  · rintro ⟨G,rfl⟩
    rw [← key]
    exact _root_.CubeSections.Quasi.indep_spectrum G (Fintype.card_fin k)
  · intro h
    obtain ⟨G,h⟩ := _root_.CubeSections.Quasi.spectrum_indep h
    exact ⟨G,h.trans (key G)⟩

private theorem positive (lo : 1 < α * 2^(d+1)) : 0 < α := by
  by_contra! h
  have : α * 2^(d+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  linarith

/-- All sections, for `2^(-d-1) < α ≤ 2^(-d)`. -/
theorem sections (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    QuasiPolynomial (2^d-1) fun k => (tail linearSizes k α).ncard := by
  exact result (_root_.CubeSections.Quasi.sections_quasi (positive lo))
    (_root_.CubeSections.fixed_growth lo hi).2.1 (_root_.CubeSections.Quasi.sections_mono α)

#print axioms sections

/-- The same for graphs. -/
theorem independent_sets (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    QuasiPolynomial (2^d-1) fun k => (tail graphs k α).ncard := by
  unfold tail
  simp only [graphs_eq]
  exact result (_root_.CubeSections.Quasi.graphs_quasi (positive lo))
    (_root_.CubeSections.fixed_growth lo hi).1 (_root_.CubeSections.Quasi.graphs_mono α)

#print axioms independent_sets

end FiniteMath.Verification.CubeSectionQuasi
