module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.CubeSectionExtraProof.Assembly
public import Review.CubeSectionExtraProof.Initial

@[expose] public section

/-! # Sections of the cube that no graph matches

The integers that occur as `|V ∩ {0,1}^n|` for real linear `V` of dimension `k`, in any
`ℝ^n`, are compared with the numbers of independent sets of graphs on `k` vertices, at
every density `α`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionGap

open Finset Filter Module
open scoped Classical

/-- Sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- The same for affine planes `o + V`. An empty section has size zero. -/
def sizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x - o ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- Numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- The members of a set of sizes that are at least `α * 2^k`. -/
def tail (S : ℕ → Set ℕ) (k : ℕ) (α : ℝ) : Set ℕ := {q ∈ S k | α * 2^k ≤ (q:ℝ)}

/-- The sizes of density at least `α` that no graph on `k` vertices has. -/
def missed (k : ℕ) (α : ℝ) : Set ℕ := tail linearSizes k α \ tail graphs k α

/-- `f k` lies between two positive multiples of `k^e` for large `k`. -/
def HasOrder (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k in atTop, (k+1)^e ≤ C*f k ∧ f k ≤ C*(k+1)^e

/-- The vectors of `W` with all coordinates `1` or `-1`. -/
def signVectors {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | x ∈ W ∧ ∀ i, x i = 1 ∨ x i = -1}

/-- Every coordinate agrees on `W`, up to sign, with one of the coordinates in `I`. -/
def Covers {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n)) : Prop :=
  ∀ j, ∃ i ∈ I, (∀ x ∈ W, x j = x i) ∨ ∀ x ∈ W, x j = -x i

/-- The coordinates in `I` take arbitrary values on `W`, and determine its elements. -/
def IsBasis {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n)) : Prop :=
  ∀ y : I → ℝ, ∃! x, x ∈ W ∧ ∀ i : I, x i = y i

/-- Affine planes give the same positive sizes. -/
theorem affine (k : ℕ) : sizes k \ {0} = linearSizes k := by
  exact _root_.CubeSections.affine_linear k

#print axioms affine

/-- Taking complements, `graphs k` is also the set of numbers of cliques. -/
theorem complement (k : ℕ) : graphs k =
    {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsClique (S : Set (Fin k))}.ncard} := by
  have key (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) :
      G.IsIndepSet (S : Set (Fin k)) ↔ Gᶜ.IsClique (S : Set (Fin k)) := by simp
  ext q
  constructor
  · rintro ⟨G,rfl⟩
    exact ⟨Gᶜ,by simp only [key]⟩
  · rintro ⟨G,rfl⟩
    exact ⟨Gᶜ,by simp only [key,compl_compl]⟩

#print axioms complement

private theorem graphs_eq (k : ℕ) : graphs k = (_root_.CliqueCounts.spectrum k : Set ℕ) := by
  rw [complement]
  ext q
  rw [mem_coe,_root_.CliqueCounts.mem_spectrum]
  have key (G : SimpleGraph (Fin k)) : #(_root_.CliqueCounts.cliques G) =
      {S : Finset (Fin k) | G.IsClique (S : Set (Fin k))}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext S
    simp
  simp only [Set.mem_ofPred_eq,key,eq_comm]

/-- Spaces in which more than five eighths of the sign patterns occur. The coordinates are
a basis up to sign, or there is one more, a signed sum of three of the basis. -/
theorem core {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (h : 5 * 2^finrank ℝ W < 8 * (signVectors W).ncard) :
    (∃ I, IsBasis W I ∧ Covers W I ∧ (signVectors W).ncard = 2^finrank ℝ W) ∨
    ∃ I j a b c, IsBasis W I ∧ j ∉ I ∧ Covers W (insert j I) ∧
      a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ e₁ e₂ e₃ : ℝ, (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧ (e₃ = 1 ∨ e₃ = -1) ∧
        ∀ x ∈ W, x j = e₁ * x a + e₂ * x b + e₃ * x c) ∧
      4 * (signVectors W).ncard = 3 * 2^finrank ℝ W := by
  have e : signVectors W = _root_.CubeSections.Signs.points W 0 := by
    ext x
    simp [signVectors,_root_.CubeSections.Signs.points,_root_.CubeSections.Signs.Sign]
  rw [e] at h ⊢
  obtain ⟨I,hI,⟨a,b⟩|⟨j,a,b,c,h1,h2,h3⟩⟩ := _root_.CubeSections.Compare.shape W h
  · exact .inl ⟨I,hI,a,b⟩
  · exact .inr ⟨I,j,a,b,c,hI,h1,h2,h3⟩

#print axioms core

/-- Groenland and Johnston, Theorem 1: the sizes above one half. -/
theorem above_half (k : ℕ) (hk : 6 ≤ k) : {q ∈ linearSizes k | 2^(k-1) < q} =
    {q | ∃ i < k, q = 2^(k-1) + 2^i} ∪ {35 * 2^(k-6)} := by
  exact _root_.CubeSections.Compare.half_list hk

#print axioms above_half

/-- The last of these sizes belongs to no graph. -/
theorem thirty_five (k : ℕ) (hk : 6 ≤ k) : 35 * 2^(k-6) ∉ graphs k := by
  rw [graphs_eq]
  exact _root_.CubeSections.Compare.half_graph hk

#print axioms thirty_five

/-- Exact range of the section family above five sixteenths, with graph exclusion. -/
theorem five (k e : ℕ) :
    (5 * 2^(k-4) + 15 * 2^e ∈ linearSizes k ↔ e + 6 ≤ k) ∧
    (e + 6 ≤ k → 5 * 2^(k-4) + 15 * 2^e ∉ graphs k) := by
  rw [graphs_eq]
  exact ⟨_root_.CubeSections.Compare.five_section_iff, fun h =>
    (_root_.CubeSections.Compare.five_mem h).2⟩

#print axioms five

/-- A finite lower bound for the number of missed sizes at every threshold up to 5/16. -/
theorem five_count (k : ℕ) (α : ℝ) (h : α ≤ 5/16) :
    k ≤ (missed k α).ncard + 5 := by
  unfold missed tail
  rw [graphs_eq]
  exact _root_.CubeSections.Compare.five_missing h k

#print axioms five_count

/-- The number of sizes that graphs miss, for `2^(-d-1) < α ≤ 2^(-d)`. It has the full
order on three intervals, a smaller order for all other `α ≤ 1/2`, and is zero above
`35/64`. -/
theorem gap {d : ℕ} {α : ℝ} (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    (α ≤ 3/16 ∨ (1/4 < α ∧ α ≤ 5/16) ∨ (1/2 < α ∧ α ≤ 35/64) →
      HasOrder (2^d-1) fun k => (missed k α).ncard) ∧
    ((3/16 < α ∧ α ≤ 1/4) ∨ (5/16 < α ∧ α ≤ 1/2) →
      ∃ C : ℕ, ∀ᶠ k in atTop, (missed k α).ncard ≤ C * (k+1)^(2^d-2)) ∧
    (35/64 < α → ∀ k ≥ 6, missed k α = ∅) := by
  have e : missed = _root_.CubeSections.Compare.missing := by
    funext k α
    unfold missed tail
    rw [show graphs k = _ from graphs_eq k]
    rfl
  rw [e]
  exact ⟨_root_.CubeSections.Compare.full_order lo hi,_root_.CubeSections.Compare.lower_order lo hi,
    fun h k hk => _root_.CubeSections.Compare.none_missing h hk⟩

#print axioms gap

/-- Ten is the least ambient dimension for 127 points on a linear nine-plane.
No graph on nine vertices has this many independent sets. -/
theorem small (d : ℕ) :
    ((∃ V : Submodule ℝ (Fin d → ℝ), finrank ℝ V = 9 ∧
      127 = {x : Fin d → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard) ↔ 10 ≤ d) ∧
    127 ∉ graphs 9 := by
  rw [graphs_eq]
  exact ⟨_root_.CliqueCounts.Deletion.ambient_127_iff d,
    _root_.CliqueCounts.Deletion.separation.2⟩

#print axioms small

attribute [local irreducible] _root_.CliqueCounts.spectrum

/-- Every smaller count in the initial interval occurs, on nine vertices and below. -/
theorem initial :
    (∀ q : ℕ, 10 ≤ q → q ≤ 126 → q ∈ graphs 9) ∧
    (∀ k q : ℕ, k ≤ 8 → k + 1 ≤ q → 4 * q ≤ 2^k → q ∈ graphs k) := by
  constructor
  · intro q lo hi
    rw [graphs_eq]
    exact _root_.CliqueCounts.Small.nine lo hi
  · intro k q hk lo hi
    rw [graphs_eq]
    exact _root_.CliqueCounts.Small.smaller hk lo hi

#print axioms initial

end FiniteMath.Verification.CubeSectionGap
