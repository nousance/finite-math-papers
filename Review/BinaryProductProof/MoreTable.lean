module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The table of stable sets and cliques determines the graph

Two families of sets that contain the empty set and all singletons are determined, up to a
bijection of the ground sets, by the pairs of disjoint members. -/

noncomputable section
namespace SignProjection.Graphs

open Set

variable {V W : Type}

/-- The empty set and the singletons belong to the family. -/
def Full (F : Set (Set V)) : Prop := ∅ ∈ F ∧ ∀ v, {v} ∈ F

section Families

variable {F F' : Set (Set V)} {E E' : Set (Set W)}

theorem below (h' : Full F') (S T : F) :
    S.val ⊆ T.val ↔ ∀ C : F', Disjoint T.val C.val → Disjoint S.val C.val := by
  constructor
  · exact fun h C d => d.mono_left h
  · intro h v hv
    by_contra no
    have := h ⟨{v}, h'.2 v⟩ (disjoint_singleton_right.2 no)
    exact disjoint_singleton_right.1 this hv

variable (e : F ≃ E) (f : F' ≃ E')

theorem order (hF' : Full F') (hE' : Full E')
    (h : ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val) (S T : F) :
    S.val ⊆ T.val ↔ (e S).val ⊆ (e T).val := by
  rw [below hF', below hE']
  constructor
  · intro a C
    have := a (f.symm C)
    rwa [h, h, f.apply_symm_apply] at this
  · intro a C
    rw [h, h]; exact a _

theorem atom (hF : Full F) (hE : Full E)
    (h : ∀ S T, S.val ⊆ T.val ↔ (e S).val ⊆ (e T).val) (v : V) :
    ∃ w, (e ⟨{v}, hF.2 v⟩).val = {w} := by
  have ne : (e ⟨{v}, hF.2 v⟩).val.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro z
    have := (h ⟨{v}, hF.2 v⟩ ⟨∅, hF.1⟩).2 (by rw [z]; exact empty_subset _)
    exact this (mem_singleton v)
  obtain ⟨w, hw⟩ := ne
  refine ⟨w, ?_⟩
  obtain ⟨T, hT⟩ := e.surjective ⟨{w}, hE.2 w⟩
  have sub : T.val ⊆ {v} := (h T ⟨{v}, hF.2 v⟩).2 (by rw [hT]; exact singleton_subset_iff.2 hw)
  rcases subset_singleton_iff_eq.1 sub with z | z
  · exfalso
    have := (h T (e.symm ⟨∅, hE.1⟩)).1 (by rw [z]; exact empty_subset _)
    rw [hT, e.apply_symm_apply] at this
    exact this (mem_singleton w)
  · have : T = ⟨{v}, hF.2 v⟩ := Subtype.ext z
    rw [← this, hT]

/-- The bijection of the ground sets. -/
theorem ground (hF : Full F) (hF' : Full F') (hE : Full E) (hE' : Full E')
    (h : ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val) :
    ∃ σ : V ≃ W, (∀ S v, v ∈ S.val ↔ σ v ∈ (e S).val) ∧ ∀ C v, v ∈ C.val ↔ σ v ∈ (f C).val := by
  have o := order e f hF' hE' h
  have o' := order f e hF hE fun C S => by rw [disjoint_comm, h, disjoint_comm]
  choose σ hσ using atom e hF hE o
  choose τ hτ using atom f hF' hE' o'
  have same : ∀ v, σ v = τ v := by
    intro v
    by_contra ne
    have := (h ⟨{v}, hF.2 v⟩ ⟨{v}, hF'.2 v⟩).2 (by rw [hσ, hτ]; exact disjoint_singleton.2 ne)
    exact disjoint_singleton.1 this rfl
  have mem : ∀ S v, v ∈ S.val ↔ σ v ∈ (e S).val := by
    intro S v
    rw [← singleton_subset_iff, ← singleton_subset_iff, ← hσ]
    exact o ⟨{v}, hF.2 v⟩ S
  have mem' : ∀ C v, v ∈ C.val ↔ σ v ∈ (f C).val := by
    intro C v
    rw [same, ← singleton_subset_iff, ← singleton_subset_iff, ← hτ]
    exact o' ⟨{v}, hF'.2 v⟩ C
  have inj : Function.Injective σ := by
    intro v w eq
    have := (mem ⟨{w}, hF.2 w⟩ v).2 (by rw [eq]; exact (mem _ w).1 (mem_singleton w))
    exact this
  have sur : Function.Surjective σ := by
    intro w
    obtain ⟨v, hv⟩ := atom e.symm hE hF (fun S T => by rw [o, e.apply_symm_apply, e.apply_symm_apply]) w
    refine ⟨v, ?_⟩
    have := (mem (e.symm ⟨{w}, hE.2 w⟩) v).1 (by rw [hv]; exact mem_singleton v)
    rwa [e.apply_symm_apply] at this
  exact ⟨.ofBijective σ ⟨inj, sur⟩, mem, mem'⟩

end Families

/-! ## Graphs -/

def stable (G : SimpleGraph V) : Set (Set V) := {S | G.IsIndepSet S}
def cliq (G : SimpleGraph V) : Set (Set V) := {C | G.IsClique C}

variable (G : SimpleGraph V) (H : SimpleGraph W)

theorem stable_full : Full (stable G) := ⟨pairwise_empty _, fun v => pairwise_singleton v _⟩
theorem cliq_full : Full (cliq G) := ⟨pairwise_empty _, fun v => pairwise_singleton v _⟩

theorem stable_compl : stable Gᶜ = cliq G := by ext S; exact G.isIndepSet_compl
theorem cliq_compl : cliq Gᶜ = stable G := by ext S; exact G.isClique_compl

variable {G H}

/-- An isomorphism carries both families over. -/
theorem table_of_iso (φ : G ≃g H) : ∃ (e : stable G ≃ stable H) (f : cliq G ≃ cliq H),
    ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val := by
  have hs : ∀ S, S ∈ stable G ↔ Equiv.setCongr φ.toEquiv S ∈ stable H := by
    intro S
    change S.Pairwise _ ↔ (φ '' S).Pairwise _
    rw [φ.injective.injOn.pairwise_image]
    refine forall₅_congr fun a _ b _ _ => ?_
    exact not_congr φ.map_adj_iff.symm
  have hc : ∀ S, S ∈ cliq G ↔ Equiv.setCongr φ.toEquiv S ∈ cliq H := by
    intro S
    change S.Pairwise _ ↔ (φ '' S).Pairwise _
    rw [φ.injective.injOn.pairwise_image]
    refine forall₅_congr fun a _ b _ _ => ?_
    exact φ.map_adj_iff.symm
  exact ⟨(Equiv.setCongr φ.toEquiv).subtypeEquiv hs, (Equiv.setCongr φ.toEquiv).subtypeEquiv hc,
    fun S C => (disjoint_image_iff φ.injective).symm⟩

theorem iso_of_table (e : stable G ≃ stable H) (f : cliq G ≃ cliq H)
    (h : ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val) : Nonempty (G ≃g H) := by
  obtain ⟨σ, -, mem⟩ := ground e f (stable_full G) (cliq_full G) (stable_full H) (cliq_full H) h
  refine ⟨⟨σ, fun {v w} => ?_⟩⟩
  constructor
  · intro a
    have pair : ({σ v, σ w} : Set W) ∈ cliq H := SimpleGraph.isClique_pair.2 fun _ => a
    have hv := (mem (f.symm ⟨_, pair⟩) v).2 (by rw [f.apply_symm_apply]; exact Or.inl rfl)
    have hw := (mem (f.symm ⟨_, pair⟩) w).2 (by rw [f.apply_symm_apply]; exact Or.inr rfl)
    exact (f.symm ⟨_, pair⟩).property hv hw fun q => a.ne (congrArg σ q)
  · intro a
    have pair : ({v, w} : Set V) ∈ cliq G := SimpleGraph.isClique_pair.2 fun _ => a
    have hv := (mem ⟨_, pair⟩ v).1 (Or.inl rfl)
    have hw := (mem ⟨_, pair⟩ w).1 (Or.inr rfl)
    exact (f ⟨_, pair⟩).property hv hw fun q => a.ne (σ.injective q)

theorem determines : (∃ (e : stable G ≃ stable H) (f : cliq G ≃ cliq H),
    ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨e, f, h⟩ => iso_of_table e f h, fun ⟨φ⟩ => table_of_iso φ⟩

theorem determines_compl : (∃ (e : stable G ≃ cliq H) (f : cliq G ≃ stable H),
    ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val) ↔ Nonempty (Gᶜ ≃g H) := by
  rw [← determines]
  constructor
  · rintro ⟨e, f, h⟩
    exact ⟨(Set.equivOfEq (stable_compl G)).trans f, (Set.equivOfEq (cliq_compl G)).trans e,
      fun S C => by
        rw [disjoint_comm]
        exact (h (Set.equivOfEq (cliq_compl G) C) (Set.equivOfEq (stable_compl G) S)).trans
          disjoint_comm⟩
  · rintro ⟨e, f, h⟩
    exact ⟨(Set.equivOfEq (cliq_compl G)).symm.trans f, (Set.equivOfEq (stable_compl G)).symm.trans e,
      fun S C => by
        rw [disjoint_comm]
        exact (h ((Set.equivOfEq (stable_compl G)).symm C)
          ((Set.equivOfEq (cliq_compl G)).symm S)).trans disjoint_comm⟩

/-- Isomorphic graphs have the same numbers. -/
theorem counts (φ : G ≃g H) : (stable G).ncard = (stable H).ncard ∧
    (cliq G).ncard = (cliq H).ncard := by
  obtain ⟨e, f, -⟩ := table_of_iso φ
  exact ⟨Nat.card_congr e, Nat.card_congr f⟩

theorem compl_counts : (stable Gᶜ).ncard = (cliq G).ncard ∧ (cliq Gᶜ).ncard = (stable G).ncard := by
  rw [stable_compl, cliq_compl]; exact ⟨rfl, rfl⟩

/-- Complements of isomorphic graphs are isomorphic. -/
def complIso (φ : G ≃g H) : Gᶜ ≃g Hᶜ :=
  ⟨φ.toEquiv, fun {v w} => by
    change Hᶜ.Adj (φ v) (φ w) ↔ _
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, φ.injective.ne_iff, φ.map_adj_iff]⟩

end SignProjection.Graphs
