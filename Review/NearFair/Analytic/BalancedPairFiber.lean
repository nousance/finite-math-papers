module

public import Review.NearFair.CircuitMass
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

abbrev PairFiber (N : Fin 3 → ℕ) (t : ℕ) := (Σ j : Fin 3, Fin (N j)) ⊕ Fin t

def fiberPairPattern (N : Fin 3 → ℕ) (t : ℕ) (x : PairFiber N t → Bool) : Prop :=
  (∑ i : Σ j : Fin 3, Fin (N j), signInt (x (Sum.inl i))) = 0 ∧
    (∑ i : Σ j : Fin 3, Fin (N j), (i.1.val - 1 : ℤ) * signInt (x (Sum.inl i))) +
      (∑ j : Fin t, signInt (x (Sum.inr j))) = 0

instance fiberPairPatternDecidable (N : Fin 3 → ℕ) (t : ℕ) :
    DecidablePred (fiberPairPattern N t) := fun _x =>
  inferInstanceAs (Decidable (_ = (0 : ℤ) ∧ _ = (0 : ℤ)))

def ForcesSignedPair {ι : Type*} (P : (ι → Bool) → Prop) : Prop :=
  ∃ i j : ι, i ≠ j ∧ ∃ s : Bool, ∀ x, P x → x i = xor s (x j)

def ForcesTheta {ι : Type*} (P : (ι → Bool) → Prop) : Prop :=
  ∃ e : Fin 6 ↪ ι, ∃ σ : Fin 6 → Bool,
    ∀ x, P x → theta (fun i => xor (σ i) (x (e i)))

end FiniteMath.NearFair.Analytic
