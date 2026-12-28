module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Computability.RE
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Review.CubeSectionSearchProof.Graph
public import Review.CubeSectionSearchProof.Effective

@[expose] public section

/-! # Computing with exact densities

The parts of Theorem C.1 that speak of algorithms. For a fraction `a/b` it is decidable whether it is a
density of sections of the binary cube, and whether it is the density of the independent sets of a graph,
with no dimension given. For `0 < a/b ≤ 1` the circuits that compare the density of a system of tests
with `a/b` are computed by one algorithm, with bounds on their depth and size that are also computed.
Computable functions and predicates are those of Mathlib, for partial recursive functions on the natural
numbers and the types coded by them. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionSearch

open Finset
open scoped Classical

/-- `S_k`: sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- `Γ(k)`: numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- `𝒮`: the densities `a / 2^k` with `k ≥ 1` and `a ∈ S_k`, together with zero. -/
def sectionDensities : Set ℝ :=
  {y | ∃ k, 1 ≤ k ∧ ∃ a ∈ linearSizes k, y = a / 2^k} ∪ {0}

/-- `𝒢`: the independence densities `a / 2^k` of graphs on `k` vertices, `a ∈ Γ(k)`. -/
def graphDensities : Set ℝ :=
  {y | ∃ k, ∃ a ∈ graphs k, y = a / 2^k}

/-- Theorem C.1, third item, last sentence, for sections: there is an algorithm that decides for a pair
`(a, b)` of natural numbers whether `a/b` belongs to `𝒮`. All elements of `𝒮` are at least zero. For
`b = 0` the quotient is read as zero, as in Mathlib. -/
theorem sections_decidable : ComputablePred fun p : ℕ × ℕ => (p.1 : ℝ) / p.2 ∈ sectionDensities := by
  exact CubeSearch.sections_computable

#print axioms sections_decidable

/-- Theorem C.1, third item, last sentence, for graphs: there is an algorithm that decides for a pair
`(a, b)` of natural numbers whether `a/b` belongs to `𝒢`. -/
theorem graphs_decidable : ComputablePred fun p : ℕ × ℕ => (p.1 : ℝ) / p.2 ∈ graphDensities := by
  exact CubeSearch.graphs_computable

#print axioms graphs_decidable

/-- Circuits with inputs `ι`, as trees: gates for NOT, and for AND and OR of any number of
arguments. A gate used twice appears twice, so the size below is at least that of the circuit with
shared gates. -/
inductive Circuit (ι : Type) where
  | input : ι → Circuit ι
  | not : Circuit ι → Circuit ι
  | and : (n : ℕ) → (Fin n → Circuit ι) → Circuit ι
  | or : (n : ℕ) → (Fin n → Circuit ι) → Circuit ι

/-- The value of a circuit on the input bits `z`. -/
def Circuit.eval {ι : Type} : Circuit ι → (ι → Bool) → Bool
  | .input i, z => z i
  | .not c, z => !(c.eval z)
  | .and _ f, z => decide (∀ i, (f i).eval z = true)
  | .or _ f, z => decide (∃ i, (f i).eval z = true)

/-- The size of a circuit: the number of its gates. -/
def Circuit.size {ι : Type} : Circuit ι → ℕ
  | .input _ => 0
  | .not c => c.size + 1
  | .and _ f => (∑ i, (f i).size) + 1
  | .or _ f => (∑ i, (f i).size) + 1

/-- The depth of a circuit: the largest number of gates on a path from an input bit, or from a gate
without arguments, to the output. -/
def Circuit.depth {ι : Type} : Circuit ι → ℕ
  | .input _ => 0
  | .not c => c.depth + 1
  | .and _ f => (univ.sup fun i => (f i).depth) + 1
  | .or _ f => (univ.sup fun i => (f i).depth) + 1

/-- A circuit with `n` input bits written in Polish notation, each gate before its arguments: `(0, i)`
stands for the input bit `i`, `(1, 1)` for NOT, and `(2, m)` and `(3, m)` for AND and OR of `m`
arguments. -/
def Circuit.word {n : ℕ} : Circuit (Fin n) → List (ℕ × ℕ)
  | .input i => [(0, i)]
  | .not c => (1, 1) :: c.word
  | .and m f => (2, m) :: (List.ofFn fun i => (f i).word).flatten
  | .or m f => (3, m) :: (List.ofFn fun i => (f i).word).flatten

/-- The integer with the binary digits `d 0, …, d (L-1)` in two's complement with `L` digits: digit
`i` has the weight `2^i`, except the last one, which has the weight `-2^(L-1)`. -/
def twos {L : ℕ} (d : Fin L → Bool) : ℤ :=
  ∑ i : Fin L, if d i then (if (i : ℕ) + 1 = L then -2 ^ (i : ℕ) else 2 ^ (i : ℕ)) else 0

/-- The integer `c_{j,l}` of a string of `m (k+2) L` bits: record `j` holds `c_{j,0}, …, c_{j,k+1}`
in this order, each with `L` digits, so digit `i` of `c_{j,l}` is the bit at the position
`((k+2) j + l) L + i`. -/
def coeff {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (l : Fin (k+2)) : ℤ :=
  twos fun i : Fin L => z (finProdFinEquiv (finProdFinEquiv (j, l), i))

/-- The string encodes a system: every `c_{j,k+1}` is nonzero. -/
def Encodes {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : Prop :=
  ∀ j, coeff z j (Fin.last (k+1)) ≠ 0

/-- The number of `x ∈ {0,1}^k` that pass every test `c_{j,0} + c_{j,1} x₁ + ⋯ + c_{j,k} x_k ∈
{0, c_{j,k+1}}` of the string. -/
def solutionCount {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : ℕ :=
  #(univ.filter fun x : Fin k → Bool => ∀ j,
    coeff z j 0 + ∑ i : Fin k, coeff z j (Fin.castSucc i).succ * (x i).toNat = 0 ∨
    coeff z j 0 + ∑ i : Fin k, coeff z j (Fin.castSucc i).succ * (x i).toNat = coeff z j (Fin.last (k+1)))

/-- The circuits of the proof modules. -/
def back {ι : Type} : CubeSectionThresholds.Circuit ι → Circuit ι
  | .input i => .input i
  | .not c => .not (back c)
  | .and n f => .and n fun i => back (f i)
  | .or n f => .or n fun i => back (f i)

theorem back_eval {ι : Type} (c : CubeSectionThresholds.Circuit ι) (z : ι → Bool) :
    (back c).eval z = c.eval z := by
  induction c with
  | input i => rfl
  | not c ih => simp only [back, Circuit.eval, CubeSectionThresholds.Circuit.eval, ih]
  | and n f ih => simp only [back, Circuit.eval, CubeSectionThresholds.Circuit.eval, ih]
  | or n f ih => simp only [back, Circuit.eval, CubeSectionThresholds.Circuit.eval, ih]

theorem back_size {ι : Type} (c : CubeSectionThresholds.Circuit ι) : (back c).size = c.size := by
  induction c with
  | input i => rfl
  | not c ih => simp only [back, Circuit.size, CubeSectionThresholds.Circuit.size, ih]
  | and n f ih => simp only [back, Circuit.size, CubeSectionThresholds.Circuit.size, ih]
  | or n f ih => simp only [back, Circuit.size, CubeSectionThresholds.Circuit.size, ih]

theorem back_depth {ι : Type} (c : CubeSectionThresholds.Circuit ι) : (back c).depth = c.depth := by
  induction c with
  | input i => rfl
  | not c ih => simp only [back, Circuit.depth, CubeSectionThresholds.Circuit.depth, ih]
  | and n f ih => simp only [back, Circuit.depth, CubeSectionThresholds.Circuit.depth, ih]
  | or n f ih => simp only [back, Circuit.depth, CubeSectionThresholds.Circuit.depth, ih]

/-- The converse translation. -/
def forth {ι : Type} : Circuit ι → CubeSectionThresholds.Circuit ι
  | .input i => .input i
  | .not c => .not (forth c)
  | .and n f => .and n fun i => forth (f i)
  | .or n f => .or n fun i => forth (f i)

theorem back_forth {ι : Type} (c : Circuit ι) : back (forth c) = c := by
  induction c with
  | input i => rfl
  | not c ih => simp only [forth, back, ih]
  | and n f ih => simp only [forth, back, ih]
  | or n f ih => simp only [forth, back, ih]

theorem back_word {n : ℕ} (c : CubeSectionThresholds.Circuit (Fin n)) : (back c).word = CubeSearch.word c := by
  induction c with
  | input i => rfl
  | not c ih => simp only [back, Circuit.word, CubeSearch.word, ih]
  | and m f ih => simp only [back, Circuit.word, CubeSearch.word, ih]
  | or m f ih => simp only [back, Circuit.word, CubeSearch.word, ih]

/-- The word determines the circuit. -/
theorem word_injective (n : ℕ) : Function.Injective (Circuit.word (n := n)) := by
  intro c c' h
  rw [← back_forth c, ← back_forth c', back_word, back_word] at h
  rw [← back_forth c, ← back_forth c', CubeSearch.word_inj h]

#print axioms word_injective

/-- Theorem C.1, second item, last sentence: there are computable functions `h` and `e` of `(a, b)` and
computable functions `F₁`, `F₂`, `F₃` of `((a, b), (k, m, L))` such that for all `0 < a ≤ b` and
`k, m, L ≥ 1` the values of `F₁`, `F₂`, `F₃` are the words of circuits of depth at most `h (a, b)` and size
at most `N^(e (a, b))`, with `N = m (k+2) L` input bits, that accept exactly the strings that encode a
system of `m` tests on `k` variables with density `< a/b`, `= a/b` and `> a/b`. -/
theorem circuits_computable : ∃ (h e : ℕ × ℕ → ℕ) (F₁ F₂ F₃ : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → List (ℕ × ℕ)),
    Computable h ∧ Computable e ∧ Computable F₁ ∧ Computable F₂ ∧ Computable F₃ ∧
    ∀ a b k m L : ℕ, 0 < a → a ≤ b → 1 ≤ k → 1 ≤ m → 1 ≤ L →
      (∃ C : Circuit (Fin (m * (k+2) * L)), C.word = F₁ ((a, b), (k, m, L)) ∧
        C.depth ≤ h (a, b) ∧ C.size ≤ (m * (k+2) * L) ^ e (a, b) ∧
        ∀ z, C.eval z = true ↔ Encodes z ∧ (solutionCount z : ℝ) / 2^k < (a:ℝ) / b) ∧
      (∃ C : Circuit (Fin (m * (k+2) * L)), C.word = F₂ ((a, b), (k, m, L)) ∧
        C.depth ≤ h (a, b) ∧ C.size ≤ (m * (k+2) * L) ^ e (a, b) ∧
        ∀ z, C.eval z = true ↔ Encodes z ∧ (solutionCount z : ℝ) / 2^k = (a:ℝ) / b) ∧
      ∃ C : Circuit (Fin (m * (k+2) * L)), C.word = F₃ ((a, b), (k, m, L)) ∧
        C.depth ≤ h (a, b) ∧ C.size ≤ (m * (k+2) * L) ^ e (a, b) ∧
        ∀ z, C.eval z = true ↔ Encodes z ∧ (a:ℝ) / b < (solutionCount z : ℝ) / 2^k := by
  obtain ⟨F, hF, H⟩ := CubeSearch.words_computable
  have hsol : ∀ {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool),
      solutionCount z = CubeSectionThresholds.Thr.solCount z := fun _ => rfl
  have henc : ∀ {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool),
      Encodes z ↔ CubeSectionThresholds.Encodes z := fun _ => Iff.rfl
  have hc : ∀ r : ℕ, Computable fun x : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => F (r, x) := fun r =>
    hF.comp ((Computable.const r).pair Computable.id)
  refine ⟨fun p => CubeSearch.depthN p.2, fun p => CubeSearch.expN p.2, fun x => F (0, x), fun x => F (1, x),
    fun x => F (2, x), (CubeSearch.prim_depth.comp Primrec.snd).to_comp,
    (CubeSearch.prim_exp.comp Primrec.snd).to_comp, hc 0, hc 1, hc 2, ?_⟩
  intro a b k m L ha hab hk hm hL
  obtain ⟨C0, w0, d0, s0, h0⟩ := H 0 a b k m L (by norm_num) ha hab hk hm hL
  obtain ⟨C1, w1, d1, s1, h1⟩ := H 1 a b k m L (by norm_num) ha hab hk hm hL
  obtain ⟨C2, w2, d2, s2, h2⟩ := H 2 a b k m L (by norm_num) ha hab hk hm hL
  exact ⟨⟨back C0, (back_word C0).trans w0, (back_depth C0).trans_le d0, (back_size C0).trans_le s0, fun z => by
      rw [back_eval, h0 z, hsol, henc]; simp⟩,
    ⟨back C1, (back_word C1).trans w1, (back_depth C1).trans_le d1, (back_size C1).trans_le s1, fun z => by
      rw [back_eval, h1 z, hsol, henc]; simp⟩,
    ⟨back C2, (back_word C2).trans w2, (back_depth C2).trans_le d2, (back_size C2).trans_le s2, fun z => by
      rw [back_eval, h2 z, hsol, henc]; simp⟩⟩

#print axioms circuits_computable

end FiniteMath.Verification.CubeSectionSearch
