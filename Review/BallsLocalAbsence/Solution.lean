module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.BallsAbsenceProof.Main

@[expose] public section

/-! # A local probability estimate

Companion to Paper 8, Rank distance in regular binary matrices, the lemma on the absence of all of
many rare local events. The groups g carry independent variables with the product law P. A second
law W on the same outcomes may be far from a product, but any event on few groups has nearly its
original probability after the other groups have been fixed. -/

noncomputable section
namespace FiniteMath.Verification.BallsLocalAbsence
open Finset
open scoped Classical

variable {G I : Type} [Fintype G] [Fintype I] {X : G → Type} [∀ g, Fintype (X g)]

/-- The probability of E under the law with weights W. -/
def pr (W : (∀ g, X g) → ℝ) (E : (∀ g, X g) → Prop) : ℝ := ∑ x with E x, W x

/-- The product law. -/
def product (w : ∀ g, X g → ℝ) (x : ∀ g, X g) : ℝ := ∏ g, w g (x g)

/-- E depends only on the groups in F. -/
def Only (F : Finset G) (E : (∀ g, X g) → Prop) : Prop := ∀ x y : ∀ g, X g, (∀ g ∈ F, x g = y g) → (E x ↔ E y)

/-- The probability of E under W after fixing the groups outside F as in x₀. -/
def conditional (W : (∀ g, X g) → ℝ) (F : Finset G) (x₀ : ∀ g, X g) (E : (∀ g, X g) → Prop) : ℝ :=
  pr W (fun x => (∀ g, g ∉ F → x g = x₀ g) ∧ E x) / pr W (fun x => ∀ g, g ∉ F → x g = x₀ g)

/-- W is a law with full support, and after fixing all but at most k groups any event on the free
groups of original probability p has probability p up to alpha p + beta, uniformly. -/
structure Admissible (w : ∀ g, X g → ℝ) (W : (∀ g, X g) → ℝ) (k : ℕ) (α β : ℝ) : Prop where
  full : ∀ x, 0 < W x
  one : ∑ x, W x = 1
  close : ∀ F : Finset G, #F ≤ k → ∀ x₀ : ∀ g, X g, ∀ E, Only F E →
    |conditional W F x₀ E - pr (product w) E| ≤ α * pr (product w) E + β

/-- The neighbors of i: the indices that use a common group, and i itself. -/
def neighbors (S : I → Finset G) (i : I) : Finset I := univ.filter fun j => j = i ∨ ¬ Disjoint (S i) (S j)

/-- V: the sum of the joint probabilities over the unordered pairs of distinct neighbors. -/
def pairs (w : ∀ g, X g → ℝ) (S : I → Finset G) (A : I → (∀ g, X g) → Prop) : ℝ :=
  (∑ i, ∑ j with j ∈ neighbors S i ∧ j ≠ i, pr (product w) (fun x => A i x ∧ A j x)) / 2

/-- Let S i be the groups of the index i, at most h of them, let there be at most n^h indices, and
let p i = P(A i) ≥ n^(-a). For every eps there are delta, D and n₀ such that for n ≥ n₀, if W is
admissible with alpha = delta and beta = n^(-D) for 2 h free groups, and q ≤ delta for the largest
sum q of p over a neighborhood, then
exp(-(1 + eps) U) ≤ W(none) ≤ exp(-(1 - eps) U + 2 V + eps), with U the sum of all p i. -/
theorem local_absence (h a : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ D n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G I : Type) [Fintype G] [Fintype I] (X : G → Type) [∀ g, Fintype (X g)] (w : ∀ g, X g → ℝ) (W : (∀ g, X g) → ℝ)
      (S : I → Finset G) (A : I → (∀ g, X g) → Prop), (∀ g x, 0 ≤ w g x) → (∀ g, ∑ x, w g x = 1) →
      Admissible w W (2 * h) δ (1 / (n : ℝ) ^ D) →
      (∀ i, #(S i) ≤ h) → (∀ i, Only (S i) (A i)) → Fintype.card I ≤ n ^ h → (∀ i, 1 / (n : ℝ) ^ a ≤ pr (product w) (A i)) →
      (∀ i, ∑ j ∈ neighbors S i, pr (product w) (A j) ≤ δ) →
        Real.exp (-((1 + ε) * ∑ i, pr (product w) (A i))) ≤ pr W (fun x => ∀ i, ¬ A i x) ∧
          pr W (fun x => ∀ i, ¬ A i x) ≤ Real.exp (-((1 - ε) * ∑ i, pr (product w) (A i)) + 2 * pairs w S A + ε) := by obtain ⟨δ, d0, D, n₀, H⟩ := BallsAbs.absence h a hε; exact ⟨δ, d0, D, n₀, fun n hn G I _ _ X _ w W S A hw _ hW hS hA hI hp hq => by have r := H n hn G I X w W S A hw ⟨hW.full, hW.one, hW.close⟩ hS hA hI hp hq; have e : pr W (fun x => ∀ i, ¬ A i x) = BallsAbs.pr W (BallsAbs.None A univ) := BallsAbs.pr_congr fun x => ⟨fun h j _ => h j, fun h j => h j (mem_univ j)⟩; rw [e]; exact r⟩

end FiniteMath.Verification.BallsLocalAbsence
