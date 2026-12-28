module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.CliqueMachineProof.MachineFinal

@[expose] public section

/-! # A Turing machine that finds a graph with a prescribed number of cliques

The machine reads n and y and writes the adjacency matrix of a graph on n vertices with exactly
y cliques, for all n and y in the theorem on intervals of exact counts. Machines, running time and
the encodings of numbers are those of Mathlib. The time is polynomial in n. It cannot be
polynomial in the number of binary digits of n and y, because the matrix has n² digits. -/

noncomputable section
namespace FiniteMath.Verification.CliqueMachine

open Finset Filter Real Computability Turing
open scoped Classical

/-- The three encodings lose nothing, and the lengths of the input and of the output are as stated. -/
theorem encodings : Function.Injective matrix ∧ Function.Injective unary ∧ Function.Injective binary ∧
    (∀ G, (matrix G).length = G.1^2) ∧
    ∀ a, a.1.1 ≤ (unary a).length ∧ (unary a).length ≤ 2*a.1.1 + 1 ∧
      (binary a).length = a.1.1.size + a.1.2.size := by
  refine ⟨_root_.CliqueMachine.matrix_injective, (Encoding.encode_injective _).comp Subtype.val_injective,
    (Encoding.encode_injective _).comp Subtype.val_injective, _root_.CliqueMachine.matrix_length, fun a => ?_⟩
  have h := _root_.CliqueMachine.InRange.bounds a.2
  rw [_root_.CliqueMachine.unary_length, _root_.CliqueMachine.binary_length]
  exact ⟨by omega, by omega, rfl⟩

#print axioms encodings

/-- A Turing machine finds the graphs in polynomial time when n is written in unary. -/
theorem machine : ∃ f : Input → Graph, (∀ a, Solves (f a) a) ∧
    Nonempty (TM2ComputableInPolyTime unary matrix f) :=
  ⟨_root_.CliqueMachine.graph, _root_.CliqueMachine.graph_solves, _root_.CliqueMachine.machine_unary⟩

#print axioms machine

/-- The same when n is written in binary, with a number of steps polynomial in n. -/
theorem machine_binary : ∃ f : Input → Graph, (∀ a, Solves (f a) a) ∧
    ∃ (M : TM2ComputableAux (Bool ⊕ Bool) Bool) (time : Polynomial ℕ), ∀ a : Input,
      Nonempty (TM2OutputsInTime M.tm ((binary a).map M.inputAlphabet.symm)
        (some ((matrix (f a)).map M.outputAlphabet.symm)) (time.eval a.1.1)) :=
  ⟨_root_.CliqueMachine.graph, _root_.CliqueMachine.graph_solves, _root_.CliqueMachine.machine_binary⟩

#print axioms machine_binary

/-- When n is written in binary, no machine finds the graphs in time polynomial in the length of
the input. -/
theorem binary_length : ¬ ∃ f : Input → Graph, (∀ a, Solves (f a) a) ∧
    Nonempty (TM2ComputableInPolyTime binary matrix f) :=
  _root_.CliqueMachine.no_machine

#print axioms binary_length

/-- In terms of n alone: for large n the machines cover all y up to 2^(n-D), where D has the same
first two terms as the deficits in the main theorem. -/
theorem range : ∃ D : ℕ → ℕ, ∀ᶠ n : ℕ in atTop, Precise n (D n) ∧
    ∀ y, n < y → y ≤ 2^(n - D n) → InRange n y :=
  _root_.CliqueMachine.range_large

#print axioms range

end FiniteMath.Verification.CliqueMachine
