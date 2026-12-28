module

public import Review.CliqueMoreProof.StepsSchedule

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.CliqueSteps

open Finset
open scoped Classical

variable {C D X Y : Type} {a b g m t ℓ : ℕ}

/-- The other cliques are the subsets of the core. -/
theorem core_count [Fintype C] [Fintype X] (E : SimpleGraph X) (sees : C → X → Prop) :
    cliqueCount (withCore E sees) = 2^Fintype.card C + meeting E sees := by
  exact count_core E sees

#print axioms core_count

/-- Vertices in different blocks are not adjacent. No clique meets two blocks, and the
contributions of the blocks add. -/
theorem blocks_add [Fintype C] [Fintype X] [Fintype Y] (E : SimpleGraph X) (F : SimpleGraph Y)
    (sees : C → X → Prop) (sees' : C → Y → Prop) :
    (∀ S : Set (C ⊕ (X ⊕ Y)), (withCore (E ⊕g F) fun c => Sum.elim (sees c) (sees' c)).IsClique S →
      ¬((∃ x, Sum.inr (Sum.inl x) ∈ S) ∧ ∃ y, Sum.inr (Sum.inr y) ∈ S)) ∧
    meeting (E ⊕g F) (fun c => Sum.elim (sees c) (sees' c)) = meeting E sees + meeting F sees' := by
  exact ⟨apart_blocks E F sees sees',add_blocks E F sees sees'⟩

#print axioms blocks_add

/-- Enlarging the core by vertices that see no further vertex leaves the number of cliques that
meet the further vertices unchanged. -/
theorem enlarge [Fintype C] [Fintype D] [Fintype X] (f : C ↪ D) (E : SimpleGraph X)
    (sees : C → X → Prop) :
    meeting E (fun d x => ∃ c, f c = d ∧ sees c x) = meeting E sees := by
  exact enlarge_core f E sees

#print axioms enlarge

/-- Pairwise nonadjacent further vertices. One that sees `j` core vertices contributes `2^j`. -/
theorem lone_vertices [Fintype C] [Fintype X] (sees : C → X → Prop) :
    meeting (⊥ : SimpleGraph X) sees = ∑ x, 2^#(univ.filter fun c => sees c x) := by
  exact lone sees

#print axioms lone_vertices

/-- The lemma on addresses. -/
theorem incomparable (room : ℓ + 1 ≤ 2^g) (r r' : Fin (2^ℓ))
    (h : address ℓ g r ⊆ address ℓ g r') : r = r' := by
  exact apart_addresses room r r' h

#print axioms incomparable

/-- The missing weight of an address. -/
theorem missing_weight (r : Fin (2^ℓ)) :
    ∑ x ∈ (address ℓ g r)ᶜ, weight x = r.val + g := by
  exact missing r

#print axioms missing_weight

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
  exact table

#print axioms address_table

/-- The sizes add up to `a + (t+1)q + g - 1`, so the groups fit into a core of `m` vertices exactly
if this is at most `m`. The block has `ℓ + 2g + t` vertices. -/
theorem group_sizes (low : g ≤ a) (ht : 1 ≤ t) :
    Fintype.card (Group a ℓ t g) = a + (t+1) * 2^ℓ + g - 1 ∧
    (Nonempty (Group a ℓ t g ↪ Fin m) ↔ a + (t+1) * 2^ℓ + g - 1 ≤ m) ∧
    Fintype.card (Block ℓ t g) = ℓ + 2*g + t := by
  exact sizes low ht

#print axioms group_sizes

/-- A clique contains at most one selector. Cliques without a selector do not depend on the data
bits. -/
theorem selectors (f : Group a ℓ t g ↪ C) (c c' : Fin t → Fin (2^ℓ) → Bool)
    (S : Set (C ⊕ Block ℓ t g)) :
    ((withCore (blockEdges ℓ t g) (blockSees f c)).IsClique S →
      ∀ i j, Sum.inr (.inl i) ∈ S → Sum.inr (.inl j) ∈ S → i = j) ∧
    ((∀ i, Sum.inr (.inl i) ∉ S) →
      ((withCore (blockEdges ℓ t g) (blockSees f c)).IsClique S ↔
        (withCore (blockEdges ℓ t g) (blockSees f c')).IsClique S)) := by
  exact one_selector f c c' S

#print axioms selectors

/-- The number of cliques that contain selector `i` and meet `P` in exactly `S`. -/
theorem selector_count [Fintype C] (f : Group a ℓ t g ↪ C) (c : Fin t → Fin (2^ℓ) → Bool)
    (i : Fin t) (S : Finset (Names ℓ g)) :
    #(univ.filter fun T : Finset (C ⊕ Block ℓ t g) =>
      (withCore (blockEdges ℓ t g) (blockSees f c)).IsClique (T : Set (C ⊕ Block ℓ t g)) ∧
        Sum.inr (.inl i) ∈ T ∧ ∀ x, Sum.inr (.inr x) ∈ T ↔ x ∈ S) =
      2^(missed a i S + #(univ.filter fun r : Fin (2^ℓ) => S ⊆ address ℓ g r ∧ c i r = true)) := by
  exact through_selector f c i S

#print axioms selector_count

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
  exact ⟨(one_edge f c i r off).1,(one_edge f c i r off).2,toggle_whole room low f c F other i r off⟩

#print axioms switch

/-- The places in one block are distinct for distinct pairs and fill `a, …, a + tq - 1`. -/
theorem places_fill (a ℓ t : ℕ) :
    (∀ (i j : Fin t) (r s : Fin (2^ℓ)), place a i r = place a j s → i = j ∧ r = s) ∧
    ∀ p, (∃ (i : Fin t) (r : Fin (2^ℓ)), place a i r = p) ↔ a ≤ p ∧ p < a + t * 2^ℓ := by
  exact fill a ℓ t

#print axioms places_fill

/-- The corollary on residues. Every residue modulo `2^b` is reached by exactly one choice of the
data. Bits at places `p` and above do not affect the residue modulo `2^p`. The choice is found one
digit at a time from the lowest: the bit for `p` is one exactly if the lower bits alone miss the
residue modulo `2^(p+1)`. -/
theorem residues {N : Finset (Fin b) → ℕ} (h : Toggles N) :
    (∀ y, ∃! w, N w ≡ y [MOD 2^b]) ∧
    (∀ p ≤ b, ∀ w w', below w p = below w' p → N w ≡ N w' [MOD 2^p]) ∧
    ∀ y w, N w ≡ y [MOD 2^b] ↔ ∀ p : Fin b, p ∈ w ↔ ¬N (below w p) ≡ y [MOD 2^(p.val+1)] := by
  exact ⟨all_residues h,fun p _ w w' e => agree h p w w' e,greedy h⟩

#print axioms residues

/-- One step of the proof. The first place not yet covered leaves `r` places, and `r ≤ 2^i`. -/
theorem one_step {i s N r : ℕ} (hg : 1 ≤ g) (le : i ≤ N) (room : N < 2^g) (up : r ≤ 2^i)
    (more : 4 * 2^s * g < r) :
    s + 2 ≤ i ∧ g < 2^(i-s-2) ∧ 4 * 2^(i-s-2) = 2^(i-s) ∧
    ∀ q t, q = 2^(i-s-2) → t = r / q - 2 → 4*q < r →
      2 ≤ t ∧ t ≤ 4 * 2^s ∧ (i-s-2) + 1 ≤ 2^g ∧ (t+1)*q + g - 1 < r ∧
      2*q ≤ r - t*q ∧ r - t*q < 3*q ∧ (i-s-2) + 2*g + t ≤ i + (2*g + 4 * 2^s) := by
  exact step hg le room up more

#print axioms one_step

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
  exact planned hs hg room low high

#print axioms schedule

end FiniteMath.Verification.CliqueSteps
end
