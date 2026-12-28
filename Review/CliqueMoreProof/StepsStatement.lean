module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # The construction of graphs with prescribed low digits, step by step

The lemmas of the three sections "Naming places with subsets", "One edge toggles one digit" and
"Fitting the blocks together" of the paper on clique counts. A graph has a complete core and
further vertices. All cliques are counted, with the empty one. -/

noncomputable section
namespace FiniteMath.Verification.CliqueSteps

open Finset
open scoped Classical

variable {C D X Y : Type} {a b g m t ℓ : ℕ}

/-! ## A core and further vertices -/

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

/-- The core `C` is a clique. The further vertices `X` have the edges of `E`, and `sees c x` says
that the core vertex `c` is adjacent to `x`. -/
def withCore (E : SimpleGraph X) (sees : C → X → Prop) : SimpleGraph (C ⊕ X) where
  Adj
    | .inl c, .inl d => c ≠ d
    | .inl c, .inr x => sees c x
    | .inr x, .inl c => sees c x
    | .inr x, .inr y => E.Adj x y
  symm := ⟨by
    rintro (c | x) (d | y) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    rintro (c | x) h
    · exact h rfl
    · exact E.loopless.irrefl _ h⟩

/-- The number of cliques that meet the further vertices. -/
def meeting [Fintype C] [Fintype X] (E : SimpleGraph X) (sees : C → X → Prop) : ℕ :=
  #(univ.filter fun S : Finset (C ⊕ X) =>
    (withCore E sees).IsClique (S : Set (C ⊕ X)) ∧ ∃ x, Sum.inr x ∈ S)

/-! ## Addresses -/

/-- The clique `P` of a block: `ℓ` positions and `g` pairs of checks, one check for each value of
a digit. -/
abbrev Names (ℓ g : ℕ) := Fin ℓ ⊕ Fin g × Bool

/-- The positions `i` with digit `r_i = 0`. -/
def zeros (ℓ r : ℕ) : Finset (Fin ℓ) := univ.filter fun i => r.testBit i.val = false

/-- The address of `r`: these positions, and the checks that name the digits of their number. -/
def address (ℓ g r : ℕ) : Finset (Names ℓ g) :=
  univ.filter fun x => match x with
    | .inl i => i ∈ zeros ℓ r
    | .inr (j, b) => (#(zeros ℓ r)).testBit j = b

/-- The number of core vertices in the group of a position or of a check. -/
def weight : Names ℓ g → ℕ
  | .inl i => 2^i.val
  | .inr _ => 1

/-! ## One block -/

/-- The vertices of a block: `t` selectors and the clique `P`. -/
abbrev Block (ℓ t g : ℕ) := Fin t ⊕ Names ℓ g

/-- The selectors are pairwise not adjacent and are adjacent to all of `P`. -/
def blockEdges (ℓ t g : ℕ) : SimpleGraph (Block ℓ t g) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => x ≠ y
  symm := ⟨by
    rintro (i | x) (j | y) h
    · exact h
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (i | x) h
    · exact h
    · exact h rfl⟩

/-- The groups of core vertices, in the order of the table: offset, one group for each position and
each check, and one data vertex for each `r`. -/
abbrev Group (a ℓ t g : ℕ) :=
  Fin (a - g + (t - 1) * 2^ℓ) ⊕ (Σ x : Names ℓ g, Fin (weight x)) ⊕ Fin (2^ℓ)

/-- The neighbours in the block. The data bit for `(i, r)` is `c i r`. -/
def groupSees (c : Fin t → Fin (2^ℓ) → Bool) : Group a ℓ t g → Block ℓ t g → Prop
  | .inl d, .inl i => d.val < a - g + i.val * 2^ℓ
  | .inl _, .inr _ => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl d), .inr y => d.1 ≠ y
  | .inr (.inr r), .inl i => c i r = true
  | .inr (.inr r), .inr y => y ∈ address ℓ g r

/-- The map `f` chooses the groups in the core. Other core vertices see nothing in the block. -/
def blockSees (f : Group a ℓ t g ↪ C) (c : Fin t → Fin (2^ℓ) → Bool) (v : C)
    (x : Block ℓ t g) : Prop :=
  ∃ d, f d = v ∧ groupSees c d x

/-- The place of the data bit `(i, r)`. -/
def place (a : ℕ) {ℓ t : ℕ} (i : Fin t) (r : Fin (2^ℓ)) : ℕ := a + i.val * 2^ℓ + r.val

/-- Change the bit `(i, r)` to one. -/
def turnOn (c : Fin t → Fin (2^ℓ) → Bool) (i : Fin t) (r : Fin (2^ℓ)) : Fin t → Fin (2^ℓ) → Bool :=
  fun j s => if j = i ∧ s = r then true else c j s

/-- The number `b_i(S)`. -/
def missed (a : ℕ) (i : Fin t) (S : Finset (Names ℓ g)) : ℕ :=
  a - g + i.val * 2^ℓ + ∑ x ∈ Sᶜ, weight x

/-! ## All residues -/

/-- The data bits toggle the places `0, …, b-1` of the number `N w`. Here `w` is the set of places
with bit one. -/
def Toggles (N : Finset (Fin b) → ℕ) : Prop :=
  ∀ w p, p ∉ w → N (insert p w) ≡ N w + 2^p.val [MOD 2^(p.val+1)]

/-- The data bits at the places below `p`. -/
def below (w : Finset (Fin b)) (p : ℕ) : Finset (Fin b) := w.filter fun q => q.val < p

/-! ## Fitting the blocks together -/

/-- Add the data edges of the places in `w`. -/
def withData (sees : C → X → Prop) (data : Fin b → C × X) (w : Finset (Fin b)) (c : C) (x : X) :
    Prop :=
  sees c x ∨ ∃ p ∈ w, data p = (c, x)

end FiniteMath.Verification.CliqueSteps
end
