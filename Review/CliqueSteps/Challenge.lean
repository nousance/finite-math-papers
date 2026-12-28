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

/-- The other cliques are the subsets of the core. -/
theorem core_count [Fintype C] [Fintype X] (E : SimpleGraph X) (sees : C → X → Prop) :
    cliqueCount (withCore E sees) = 2^Fintype.card C + meeting E sees := by
  sorry

/-- Vertices in different blocks are not adjacent. No clique meets two blocks, and the
contributions of the blocks add. -/
theorem blocks_add [Fintype C] [Fintype X] [Fintype Y] (E : SimpleGraph X) (F : SimpleGraph Y)
    (sees : C → X → Prop) (sees' : C → Y → Prop) :
    (∀ S : Set (C ⊕ (X ⊕ Y)), (withCore (E ⊕g F) fun c => Sum.elim (sees c) (sees' c)).IsClique S →
      ¬((∃ x, Sum.inr (Sum.inl x) ∈ S) ∧ ∃ y, Sum.inr (Sum.inr y) ∈ S)) ∧
    meeting (E ⊕g F) (fun c => Sum.elim (sees c) (sees' c)) = meeting E sees + meeting F sees' := by
  sorry

/-- Enlarging the core by vertices that see no further vertex leaves the number of cliques that
meet the further vertices unchanged. -/
theorem enlarge [Fintype C] [Fintype D] [Fintype X] (f : C ↪ D) (E : SimpleGraph X)
    (sees : C → X → Prop) :
    meeting E (fun d x => ∃ c, f c = d ∧ sees c x) = meeting E sees := by
  sorry

/-- Pairwise nonadjacent further vertices. One that sees `j` core vertices contributes `2^j`. -/
theorem lone_vertices [Fintype C] [Fintype X] (sees : C → X → Prop) :
    meeting (⊥ : SimpleGraph X) sees = ∑ x, 2^#(univ.filter fun c => sees c x) := by
  sorry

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

/-- The lemma on addresses. -/
theorem incomparable (room : ℓ + 1 ≤ 2^g) (r r' : Fin (2^ℓ))
    (h : address ℓ g r ⊆ address ℓ g r') : r = r' := by
  sorry

/-- The missing weight of an address. -/
theorem missing_weight (r : Fin (2^ℓ)) :
    ∑ x ∈ (address ℓ g r)ᶜ, weight x = r.val + g := by
  sorry

/-- The table for `ℓ = g = 2`: the positions, their number with its two digits as checks (the
higher digit first), and the missing weight. -/
theorem address_table :
    (address 2 2 0 = {.inl 0, .inl 1, .inr (1, true), .inr (0, false)} ∧
      ∑ x ∈ (address 2 2 0)ᶜ, weight x = 0 + 2) ∧
    (address 2 2 1 = {.inl 1, .inr (1, false), .inr (0, true)} ∧
      ∑ x ∈ (address 2 2 1)ᶜ, weight x = 1 + 2) ∧
    (address 2 2 2 = {.inl 0, .inr (1, false), .inr (0, true)} ∧
      ∑ x ∈ (address 2 2 2)ᶜ, weight x = 2 + 2) ∧
    (address 2 2 3 = {.inr (1, false), .inr (0, false)} ∧
      ∑ x ∈ (address 2 2 3)ᶜ, weight x = 3 + 2) := by
  sorry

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

/-- The sizes add up to `a + (t+1)q + g - 1`, so the groups fit into a core of `m` vertices exactly
if this is at most `m`. The block has `ℓ + 2g + t` vertices. -/
theorem group_sizes (low : g ≤ a) (ht : 1 ≤ t) :
    Fintype.card (Group a ℓ t g) = a + (t+1) * 2^ℓ + g - 1 ∧
    (Nonempty (Group a ℓ t g ↪ Fin m) ↔ a + (t+1) * 2^ℓ + g - 1 ≤ m) ∧
    Fintype.card (Block ℓ t g) = ℓ + 2*g + t := by
  sorry

/-- A clique contains at most one selector. Cliques without a selector do not depend on the data
bits. -/
theorem selectors (f : Group a ℓ t g ↪ C) (c c' : Fin t → Fin (2^ℓ) → Bool)
    (S : Set (C ⊕ Block ℓ t g)) :
    ((withCore (blockEdges ℓ t g) (blockSees f c)).IsClique S →
      ∀ i j, Sum.inr (.inl i) ∈ S → Sum.inr (.inl j) ∈ S → i = j) ∧
    ((∀ i, Sum.inr (.inl i) ∉ S) →
      ((withCore (blockEdges ℓ t g) (blockSees f c)).IsClique S ↔
        (withCore (blockEdges ℓ t g) (blockSees f c')).IsClique S)) := by
  sorry

/-- The number `b_i(S)`. -/
def missed (a : ℕ) (i : Fin t) (S : Finset (Names ℓ g)) : ℕ :=
  a - g + i.val * 2^ℓ + ∑ x ∈ Sᶜ, weight x

/-- The number of cliques that contain selector `i` and meet `P` in exactly `S`. -/
theorem selector_count [Fintype C] (f : Group a ℓ t g ↪ C) (c : Fin t → Fin (2^ℓ) → Bool)
    (i : Fin t) (S : Finset (Names ℓ g)) :
    #(univ.filter fun T : Finset (C ⊕ Block ℓ t g) =>
      (withCore (blockEdges ℓ t g) (blockSees f c)).IsClique (T : Set (C ⊕ Block ℓ t g)) ∧
        Sum.inr (.inl i) ∈ T ∧ ∀ x, Sum.inr (.inr x) ∈ T ↔ x ∈ S) =
      2^(missed a i S + #(univ.filter fun r : Fin (2^ℓ) => S ⊆ address ℓ g r ∧ c i r = true)) := by
  sorry

/-- The lemma on one data bit. The bit is one edge, between selector `i` and the data vertex for
`r`. The graph may have other further vertices `Y`, not adjacent to the block. -/
theorem switch [Fintype C] [Fintype Y] (room : ℓ + 1 ≤ 2^g) (low : g ≤ a)
    (f : Group a ℓ t g ↪ C) (c : Fin t → Fin (2^ℓ) → Bool) (F : SimpleGraph Y)
    (other : C → Y → Prop) (i : Fin t) (r : Fin (2^ℓ)) (off : c i r = false) :
    (∀ v x, blockSees f (turnOn c i r) v x ↔
      blockSees f c v x ∨ (v = f (.inr (.inr r)) ∧ x = .inl i)) ∧
    ¬blockSees f c (f (.inr (.inr r))) (.inl i) ∧
    cliqueCount (withCore (blockEdges ℓ t g ⊕g F)
        fun v => Sum.elim (blockSees f (turnOn c i r) v) (other v)) ≡
      cliqueCount (withCore (blockEdges ℓ t g ⊕g F)
        fun v => Sum.elim (blockSees f c v) (other v)) + 2^place a i r
      [MOD 2^(place a i r + 1)] := by
  sorry

/-- The places in one block are distinct for distinct pairs and fill `a, …, a + tq - 1`. -/
theorem places_fill (a ℓ t : ℕ) :
    (∀ (i j : Fin t) (r s : Fin (2^ℓ)), place a i r = place a j s → i = j ∧ r = s) ∧
    ∀ p, (∃ (i : Fin t) (r : Fin (2^ℓ)), place a i r = p) ↔ a ≤ p ∧ p < a + t * 2^ℓ := by
  sorry

/-! ## All residues -/

/-- The data bits toggle the places `0, …, b-1` of the number `N w`. Here `w` is the set of places
with bit one. -/
def Toggles (N : Finset (Fin b) → ℕ) : Prop :=
  ∀ w p, p ∉ w → N (insert p w) ≡ N w + 2^p.val [MOD 2^(p.val+1)]

/-- The data bits at the places below `p`. -/
def below (w : Finset (Fin b)) (p : ℕ) : Finset (Fin b) := w.filter fun q => q.val < p

/-- The corollary on residues. Every residue modulo `2^b` is reached by exactly one choice of the
data. Bits at places `p` and above do not affect the residue modulo `2^p`. The choice is found one
digit at a time from the lowest: the bit for `p` is one exactly if the lower bits alone miss the
residue modulo `2^(p+1)`. -/
theorem residues {N : Finset (Fin b) → ℕ} (h : Toggles N) :
    (∀ y, ∃! w, N w ≡ y [MOD 2^b]) ∧
    (∀ p ≤ b, ∀ w w', below w p = below w' p → N w ≡ N w' [MOD 2^p]) ∧
    ∀ y w, N w ≡ y [MOD 2^b] ↔ ∀ p : Fin b, p ∈ w ↔ ¬N (below w p) ≡ y [MOD 2^(p.val+1)] := by
  sorry

/-! ## Fitting the blocks together -/

/-- Add the data edges of the places in `w`. -/
def withData (sees : C → X → Prop) (data : Fin b → C × X) (w : Finset (Fin b)) (c : C) (x : X) :
    Prop :=
  sees c x ∨ ∃ p ∈ w, data p = (c, x)

/-- One step of the proof. The first place not yet covered leaves `r` places, and `r ≤ 2^i`. -/
theorem one_step {i s N r : ℕ} (hg : 1 ≤ g) (le : i ≤ N) (room : N < 2^g) (up : r ≤ 2^i)
    (more : 4 * 2^s * g < r) :
    s + 2 ≤ i ∧ g < 2^(i-s-2) ∧ 4 * 2^(i-s-2) = 2^(i-s) ∧
    ∀ q t, q = 2^(i-s-2) → t = r / q - 2 → 4*q < r →
      2 ≤ t ∧ t ≤ 4 * 2^s ∧ (i-s-2) + 1 ≤ 2^g ∧ (t+1)*q + g - 1 < r ∧
      2*q ≤ r - t*q ∧ r - t*q < 3*q ∧ (i-s-2) + 2*g + t ≤ i + (2*g + 4 * 2^s) := by
  sorry

/-- The proposition on the schedule, with `M = 2^s` and `e = 2g + 4M`. The graphs of the family
differ only in the `b` data edges, one for each place. -/
theorem schedule {s N : ℕ} (hs : 0 < s) (hg : 0 < g) (room : N < 2^g)
    (low : g ≤ m) (high : m ≤ 2^N) :
    ∃ (b k : ℕ) (X : Type) (_ : Fintype X) (E : SimpleGraph X) (sees : Fin m → X → Prop)
      (data : Fin b → Fin m × X),
      b ≤ m ∧ m - b ≤ 4 * 2^s * g ∧ Fintype.card X = k ∧
      k ≤ g + N * (N + s + 2*(2*g + 4 * 2^s)) / (2*s) ∧
      Function.Injective data ∧ (∀ p, ¬sees (data p).1 (data p).2) ∧
      Toggles (fun w => cliqueCount (withCore E (withData sees data w))) ∧
      ∀ w, meeting E (withData sees data w) ≤ k * 2^(m + N + (2*g + 4 * 2^s)) := by
  sorry

end FiniteMath.Verification.CliqueSteps
end
