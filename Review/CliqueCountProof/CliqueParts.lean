module

public import Review.CliqueCountProof.CliqueUpperWindow

@[expose] public section
/-!
# Counting cliques in two induced subgraphs

An embedded graph accounts for exactly the cliques contained in its
vertex set. When no edge crosses between the two exclusive parts, it
suffices to subtract the contribution of their overlap once.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W]

def contained (G : SimpleGraph V) (A : Finset V) :=
  (cliques G).filter fun S => S ⊆ A

@[simp] lemma mem_contained {G : SimpleGraph V} {A S : Finset V} :
    S ∈ contained G A ↔ G.IsClique (S : Set V) ∧ S ⊆ A := by simp [contained]

theorem complete_count {G : SimpleGraph V} {A : Finset V}
    (h : G.IsClique (A : Set V)) : #(contained G A) = 2^#A := by
  have he : contained G A = A.powerset := by
    ext S
    rw [mem_contained,mem_powerset]
    exact ⟨And.right,fun hs => ⟨h.subset (coe_subset.mpr hs),hs⟩⟩
  rw [he,card_powerset]

theorem induced_count {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (he : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) :
    #(contained H (univ.map f)) = #(cliques G) := by
  symm
  apply card_bij (fun S _ => S.map f)
  · intro S hs
    apply mem_contained.mpr
    refine ⟨?_,map_subset_map.mpr (subset_univ _)⟩
    intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact (he a b).mpr (mem_cliques.mp hs ha hb (fun h => hne (congrArg _ h)))
  · exact fun _ _ _ _ eq => map_injective f eq
  · intro T ht
    obtain ⟨hc,hs⟩ := mem_contained.mp ht
    refine ⟨T.preimage f f.injective.injOn,mem_cliques.mpr ?_,?_⟩
    · intro x hx y hy hne
      exact (he x y).mp (hc (mem_preimage.mp hx) (mem_preimage.mp hy) (f.injective.ne hne))
    · ext i
      refine ⟨fun hi => ?_,fun hi => ?_⟩
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact mem_preimage.mp hj
      · obtain ⟨j,_,rfl⟩ := mem_map.mp (hs hi)
        exact mem_map.mpr ⟨j,mem_preimage.mpr hi,rfl⟩

theorem split_count [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (noEdge : ∀ x ∉ B, ∀ y ∉ A, ¬G.Adj x y) :
    #(cliques G) + #(contained G (A ∩ B)) = #(contained G A) + #(contained G B) := by
  have h1 : contained G A ∪ contained G B = cliques G := by
    ext S
    rw [mem_union,mem_contained,mem_contained,mem_cliques]
    refine ⟨fun h => h.elim And.left And.left,fun h => ?_⟩
    by_cases ha : S ⊆ A
    · exact Or.inl ⟨h,ha⟩
    right
    refine ⟨h,?_⟩
    obtain ⟨y,hy,hn⟩ := not_subset.mp ha
    intro x hx
    by_contra hb
    have hn' : x ≠ y := fun eq => hb (eq ▸ (cover y).resolve_left hn)
    exact noEdge x hb y hn (h hx hy hn')
  have h2 : contained G A ∩ contained G B = contained G (A ∩ B) := by
    ext S
    rw [mem_inter, mem_contained, mem_contained,mem_contained,subset_inter_iff]
    tauto
  rw [← h1,← h2,card_union_add_card_inter]

theorem graph_mem {n y : ℕ} (G : SimpleGraph V) (hn : Fintype.card V = n)
    (hy : #(cliques G) = y) : y ∈ spectrum n := by
  let e := Fintype.equivFinOfCardEq hn
  let H := G.comap e.symm
  have eq : #(contained H (univ.map e.toEmbedding)) = #(cliques G) :=
    induced_count e.toEmbedding (fun x y => by simp [H])
  have hu : univ.map e.toEmbedding = univ := by
    ext i
    obtain ⟨x,rfl⟩ := e.surjective i
    exact (mem_map' e.toEmbedding).trans (by simp)
  rw [hu] at eq
  refine mem_spectrum.mpr ⟨H,?_⟩
  simpa [contained] using eq.trans hy

theorem trivial_bound (G : SimpleGraph V) : #(cliques G) ≤ 2^Fintype.card V := by
  simpa using card_le_univ (cliques G)

/-- The exterior of a complete core A. -/
structure Part (A X : Type) where
  edges : SimpleGraph X
  link : A → X → Prop

def partGraph {A X : Type} (P : Part A X) : SimpleGraph (A ⊕ X) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr x => P.link a x
    | .inr x, .inl a => P.link a x
    | .inr x, .inr y => P.edges.Adj x y
  symm := by
    constructor
    rintro (a|x) (b|y) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact P.edges.symm.symm _ _ h
  loopless := by
    constructor
    rintro (a|x)
    · exact fun h => h rfl
    · exact P.edges.loopless.irrefl _

def core (A X : Type) [Fintype A] : Finset (A ⊕ X) := univ.map Function.Embedding.inl

variable {A X : Type} [Fintype A]

@[simp] lemma inl_core (a : A) : Sum.inl a ∈ core A X := mem_map.mpr ⟨_,mem_univ a,rfl⟩

@[simp] lemma inr_core (x : X) : Sum.inr x ∉ core A X := by
  intro h
  obtain ⟨_,_,he⟩ := mem_map.mp h
  cases he

@[simp] lemma card_core (A X : Type) [Fintype A] : #(core A X) = Fintype.card A := by
  simp [core]

lemma core_complete (P : Part A X) : (partGraph P).IsClique (core A X : Set (A ⊕ X)) := by
  intro x hx y hy hne
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := mem_map.mp hy
  exact fun h => hne (congrArg _ h)

variable [Fintype X]

lemma core_le (P : Part A X) : 2^Fintype.card A ≤ #(cliques (partGraph P)) := by
  have h := complete_count (core_complete P)
  rw [card_core] at h
  rw [← h]
  exact card_le_card (fun _ hs => mem_cliques.mpr (mem_contained.mp hs).1)

end CliqueCounts
