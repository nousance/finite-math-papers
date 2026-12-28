module

public import Review.CliqueCountProof.CliqueFibres
public import Review.CliqueCountProof.CliqueParts

@[expose] public section
/-!
# Edge replacement (Erdős and Erné, 1986, p. 236)

Delete an edge ab and add a vertex with neighbourhood N(a) ∩ N(b).
Cliques containing both endpoints exchange them for the new vertex.
All other cliques survive verbatim.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {k : ℕ}

def restricted (G : SimpleGraph (Fin k)) (U : Finset (Fin k)) :=
  (cliques G).filter (fun s => s ⊆ U)

lemma bottom_count (U : Finset (Fin k)) : #(restricted ⊥ U) = #U+1 := by
  have he : restricted ⊥ U = insert ∅ (U.image fun i => {i}) := by
    ext S
    rw [restricted,mem_filter,mem_cliques,mem_insert,mem_image]
    constructor
    · rintro ⟨hc,hu⟩
      have hs : #S ≤ 1 := card_le_one.mpr fun i hi j hj =>
        by_contra fun h => hc hi hj h
      rcases eq_empty_or_nonempty S with rfl|hne
      · exact Or.inl rfl
      obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr hne))
      exact Or.inr ⟨i,hu (mem_singleton_self _),rfl⟩
    · rintro (rfl|⟨i,hi,rfl⟩)
      · simp
      · simp [hi]
  rw [he,card_insert_of_notMem (by simp),card_image_of_injective _ singleton_injective]

namespace Padding
variable {V : Type} [Fintype V]

def replace (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some x => G.Adj a x ∧ G.Adj b x
    | some x, none => G.Adj a x ∧ G.Adj b x
    | some x, some y => G.Adj x y ∧ ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)
  symm := by
    constructor
    rintro (_|x) (_|y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,fun he => h.2.2 he.symm,fun he => h.2.1 he.symm⟩
  loopless := by
    constructor
    rintro (_|x)
    · exact id
    · exact fun h => G.loopless.irrefl _ h.1

def pack (a b : V) (S : Finset V) : Finset (Option V) :=
  univ.filter fun
    | none => a ∈ S ∧ b ∈ S
    | some x => x ∈ S ∧ ¬(a ∈ S ∧ b ∈ S ∧ (x = a ∨ x = b))

def unpack (a b : V) (T : Finset (Option V)) : Finset V :=
  univ.filter fun x => some x ∈ T ∨ (none ∈ T ∧ (x = a ∨ x = b))

variable {G : SimpleGraph V} {a b : V} {S : Finset V} {T : Finset (Option V)}

@[simp] private lemma pack_none : none ∈ pack a b S ↔ a ∈ S ∧ b ∈ S := by simp [pack]

@[simp] private lemma pack_some (x : V) :
    some x ∈ pack a b S ↔ x ∈ S ∧ ¬(a ∈ S ∧ b ∈ S ∧ (x = a ∨ x = b)) := by simp [pack]

@[simp] private lemma mem_unpack (x : V) :
    x ∈ unpack a b T ↔ some x ∈ T ∨ (none ∈ T ∧ (x = a ∨ x = b)) := by simp [unpack]

private lemma left (a b : V) (S : Finset V) : unpack a b (pack a b S) = S := by
  ext x
  rw [mem_unpack,pack_none,pack_some]
  grind

private lemma right (he : G.Adj a b) (ht : T ∈ cliques (replace G a b)) :
    pack a b (unpack a b T) = T := by
  have hc := mem_cliques.mp ht
  have pair (ha : some a ∈ T) (hb : some b ∈ T) : False :=
    (hc ha hb (fun eq => he.ne (Option.some.inj eq))).2.1 ⟨rfl,rfl⟩
  have avoids (hn : none ∈ T) : some a ∉ T ∧ some b ∉ T :=
    ⟨fun ha => G.loopless.irrefl _ (hc hn ha (by simp)).1,
      fun hb => G.loopless.irrefl _ (hc hn hb (by simp)).2⟩
  ext i
  cases i
  · rw [pack_none,mem_unpack,mem_unpack]
    grind
  · rw [pack_some,mem_unpack,mem_unpack,mem_unpack]
    grind

private lemma pack_clique (hs : S ∈ cliques G) (a b : V) :
    pack a b S ∈ cliques (replace G a b) := by
  have hc := mem_cliques.mp hs
  have sees (hn : none ∈ pack a b S) (x : V) (hx : some x ∈ pack a b S) :
      G.Adj a x ∧ G.Adj b x := by
    obtain ⟨ha,hb⟩ := pack_none.mp hn
    obtain ⟨hm,h⟩ := (pack_some _).mp hx
    exact ⟨hc ha hm (fun he => h ⟨ha,hb,.inl he.symm⟩),
      hc hb hm (fun he => h ⟨ha,hb,.inr he.symm⟩)⟩
  apply mem_cliques.mpr
  rintro (_|x) hx (_|y) hy h
  · exact (h rfl).elim
  · exact sees hx y hy
  · exact sees hy x hx
  · obtain ⟨ha,hx⟩ := (pack_some _).mp hx
    obtain ⟨hb,hy⟩ := (pack_some _).mp hy
    exact ⟨hc ha hb (fun he => h (congrArg _ he)),by grind,by grind⟩

private lemma unpack_clique (he : G.Adj a b) (ht : T ∈ cliques (replace G a b)) :
    unpack a b T ∈ cliques G := by
  have hc := mem_cliques.mp ht
  have sees (hn : none ∈ T) (x : V) (hx : some x ∈ T) :
      G.Adj a x ∧ G.Adj b x := hc hn hx (by simp)
  apply mem_cliques.mpr
  intro x h1 y h2 h
  rcases (mem_unpack _).mp h1 with hx | ⟨hn,rfl|rfl⟩ <;>
    rcases (mem_unpack _).mp h2 with hy | ⟨hk,rfl|rfl⟩
  · exact (hc hx hy (fun eq => h (Option.some.inj eq))).1
  · exact (sees hk _ hx).1.symm
  · exact (sees hk _ hx).2.symm
  · exact (sees hn _ hy).1
  · exact (h rfl).elim
  · exact he
  · exact (sees hn _ hy).2
  · exact he.symm
  · exact (h rfl).elim

theorem same_count (he : G.Adj a b) : #(cliques (replace G a b)) = #(cliques G) := by
  symm
  apply card_bij (fun S _ => pack a b S)
  · exact fun _ hs => pack_clique hs a b
  · intro S _ R _ h
    simpa only [left] using congrArg (unpack a b) h
  · exact fun T ht => ⟨_,unpack_clique he ht,right he ht⟩

end Padding

/-- Any attained count at least as large as the minimum at the next order persists. -/
theorem pad_one {v y : ℕ} (hv : v+1 < y) (h : y ∈ spectrum v) : y ∈ spectrum (v+1) := by
  obtain ⟨G,he⟩ := mem_spectrum.mp h
  have : ∃ a b, G.Adj a b := by
    by_contra! hempty
    have hb : G = ⊥ := by ext x y; simp [hempty]
    rw [hb] at he
    have hc := bottom_count (univ : Finset (Fin v))
    simp [restricted] at hc
    omega
  obtain ⟨a,b,hedge⟩ := this
  exact graph_mem _ (by simp) ((Padding.same_count hedge).trans he)

theorem pad {v n y : ℕ} (hv : v ≤ n) (hn : n < y) (h : y ∈ spectrum v) :
    y ∈ spectrum n := by
  induction n, hv using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact pad_one hn (ih (by omega))

end CliqueCounts
