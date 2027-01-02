module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Review.BallsSpectrumProof.Pattern

@[expose] public section

/-! # Evaluating a finite pattern

Companion to Paper 8, The largest rank balls in regular binary matrices, Section 5.1. G is a finite simple
bipartite graph with a rows and b columns. -/

noncomputable section
namespace FiniteMath.Verification.BallsFinitePattern
open Finset
open scoped Classical

/-- The letters 0, e₁, ..., e_r. -/
def A (r : ℕ) : Finset (Fin r → ℕ) := insert 0 (univ.image fun i => Pi.single i 1)

/-- The cube {0, 1}^r. -/
def Q (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => {0, 1}

/-- The probability that all edges of G get scalar product zero, with independent uniform row letters
from S and column letters from T. -/
def compatible {r a b : ℕ} (S T : Finset (Fin r → ℕ)) (G : Finset (Fin a × Fin b)) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      ∀ e ∈ G, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} : ℝ) / ((#S : ℝ) ^ a * (#T : ℝ) ^ b)

/-- P(G): the average over the two orientations. -/
def P {a b : ℕ} (r : ℕ) (G : Finset (Fin a × Fin b)) : ℝ :=
  (compatible (A r) (Q r) G + compatible (Q r) (A r) G) / 2

/-- The same probability, requiring also the letter zero at the marked rows R and the marked columns C. -/
def marked {r a b : ℕ} (S T : Finset (Fin r → ℕ)) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a))
    (C : Finset (Fin b)) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      (∀ e ∈ G, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ (∀ i ∈ R, p.1 i = 0) ∧ ∀ j ∈ C, p.2 j = 0} : ℝ) /
    ((#S : ℝ) ^ a * (#T : ℝ) ^ b)

/-- N(U): the columns with a neighbor in U. -/
def neighbors {a b : ℕ} (G : Finset (Fin a × Fin b)) (U : Finset (Fin a)) : Finset (Fin b) := {j | ∃ i ∈ U, (i, j) ∈ G}

/-- The unordered families {U₁, ..., U_k} of k disjoint nonempty sets of rows. -/
def families (a k : ℕ) : Finset (Finset (Finset (Fin a))) :=
  {F | #F = k ∧ (∀ U ∈ F, U.Nonempty) ∧ (F : Set (Finset (Fin a))).PairwiseDisjoint id}

/-- The graph with rows and columns exchanged. -/
def swapped {a b : ℕ} (G : Finset (Fin a × Fin b)) : Finset (Fin b × Fin a) := G.map (Equiv.prodComm _ _).toEmbedding

/-- The independent sets of G, as pairs of a set of rows and a set of columns. -/
def independent {a b : ℕ} (G : Finset (Fin a × Fin b)) : Finset (Finset (Fin a) × Finset (Fin b)) :=
  {s | ∀ e ∈ G, ¬ (e.1 ∈ s.1 ∧ e.2 ∈ s.2)}

/-- Two squares sharing the row 0: rows 0, 1 on columns 0, 1 and rows 0, 2 on columns 2, 3. -/
def twoSquares : Finset (Fin 3 × Fin 4) := {e | e.1 = 0 ∨ (e.1 = 1 ∧ e.2 < 2) ∨ (e.1 = 2 ∧ 2 ≤ e.2)}

/-- The displayed formula for the orientation with row letters from A. -/
theorem finite_sum {r a b : ℕ} (G : Finset (Fin a × Fin b)) :
    compatible (A r) (Q r) G = 1 / ((r : ℝ) + 1) ^ a * ∑ k ∈ range (min a r + 1), (r.descFactorial k : ℝ) *
      ∑ F ∈ families a k, (1 / 2) ^ ∑ U ∈ F, #(neighbors G U) := BallsSpec.finite_sum G

/-- Transpose and average. -/
theorem average {r a b : ℕ} (G : Finset (Fin a × Fin b)) :
    P r G = (compatible (A r) (Q r) G + compatible (A r) (Q r) (swapped G)) / 2 := by
  have h := BallsConc.compat_swap (BallsRect.Q r) (BallsRect.A r) G
  change (_ + BallsRect.compatible (BallsRect.Q r) (BallsRect.A r) G) / 2 = _
  rw [h]; rfl

/-- For marked vertices first pay for their zero letters and delete them within each orientation. The lists
e and f name the remaining rows and columns. -/
theorem marks {r a b a' b' : ℕ} (hr : 1 ≤ r) {S T : Finset (Fin r → ℕ)}
    (o : (S = A r ∧ T = Q r) ∨ (S = Q r ∧ T = A r)) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b))
    (e : Fin a' → Fin a) (f : Fin b' → Fin b) (he : Function.Injective e) (hf : Function.Injective f)
    (re : ∀ i, i ∉ R ↔ ∃ i', e i' = i) (rf : ∀ j, j ∉ C ↔ ∃ j', f j' = j) :
    marked S T G R C = (1 / (#S : ℝ)) ^ #R * (1 / (#T : ℝ)) ^ #C *
      compatible S T ({p | (e p.1, f p.2) ∈ G} : Finset (Fin a' × Fin b')) := by
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact BallsSpec.delete (BallsConc.alph_A hr) G R C e f he hf re rf
  · exact BallsSpec.delete (BallsConc.alph_Q hr) G R C e f he hf re rf

/-- At radius one this counts independent sets. -/
theorem radius_one {a b : ℕ} (G : Finset (Fin a × Fin b)) : P 1 G = #(independent G) / 2 ^ (a + b) := BallsSpec.radius_one G

/-- Four forbidden cells on a square: seven independent sets. -/
theorem one_square : #(independent (univ : Finset (Fin 2 × Fin 2))) = 7 := by
  have : independent (univ : Finset (Fin 2 × Fin 2)) = univ.filter fun s => ∀ e : Fin 2 × Fin 2, ¬ (e.1 ∈ s.1 ∧ e.2 ∈ s.2) := by
    ext s; simp [independent]
  rw [this]; decide +kernel

/-- Two squares sharing one row: 29 independent sets, 4 with the common row and 5² without it. -/
theorem two_squares : #(independent twoSquares) = 29 ∧ #{s ∈ independent twoSquares | 0 ∈ s.1} = 4 ∧
    #{s ∈ independent twoSquares | 0 ∉ s.1} = 5 ^ 2 := by
  have t : ∀ s : Finset (Fin 3) × Finset (Fin 4), s ∈ independent twoSquares ↔
      ∀ e : Fin 3 × Fin 4, (e.1 = 0 ∨ (e.1 = 1 ∧ e.2 < 2) ∨ (e.1 = 2 ∧ 2 ≤ e.2)) → ¬ (e.1 ∈ s.1 ∧ e.2 ∈ s.2) := by
    intro s; simp only [independent, twoSquares, mem_filter, mem_univ, true_and]
  have h1 : ({s ∈ independent twoSquares | 0 ∈ s.1} : Finset _) = univ.filter fun s =>
      (∀ e : Fin 3 × Fin 4, (e.1 = 0 ∨ (e.1 = 1 ∧ e.2 < 2) ∨ (e.1 = 2 ∧ 2 ≤ e.2)) → ¬ (e.1 ∈ s.1 ∧ e.2 ∈ s.2)) ∧ 0 ∈ s.1 := by
    ext s; rw [mem_filter, mem_filter, t]; simp
  have h2 : ({s ∈ independent twoSquares | 0 ∉ s.1} : Finset _) = univ.filter fun s =>
      (∀ e : Fin 3 × Fin 4, (e.1 = 0 ∨ (e.1 = 1 ∧ e.2 < 2) ∨ (e.1 = 2 ∧ 2 ≤ e.2)) → ¬ (e.1 ∈ s.1 ∧ e.2 ∈ s.2)) ∧ 0 ∉ s.1 := by
    ext s; rw [mem_filter, mem_filter, t]; simp
  have e1 : #{s ∈ independent twoSquares | 0 ∈ s.1} = 4 := by rw [h1]; decide +kernel
  have e2 : #{s ∈ independent twoSquares | 0 ∉ s.1} = 25 := by rw [h2]; decide +kernel
  refine ⟨?_, e1, e2⟩
  rw [← card_filter_add_card_filter_not (s := independent twoSquares) fun s => 0 ∈ s.1, e1, e2]

end FiniteMath.Verification.BallsFinitePattern
