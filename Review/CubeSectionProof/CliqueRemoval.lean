module

public import Review.CliqueCountProof.CliqueUpperWindow

@[expose] public section
/-!
# Counting on a subset by deleting a vertex and its conflicts
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

variable {V : Type*}

def family (G : SimpleGraph V) (S : Finset V) :=
  S.powerset.filter fun A : Finset V => G.IsClique (A : Set V)

def num (G : SimpleGraph V) (S : Finset V) := #(family G S)

def conflicts (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S.filter fun u => u ≠ v ∧ ¬ G.Adj v u

def rest (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S.erase v \ conflicts G S v

variable {G : SimpleGraph V} {S A T : Finset V} {u v : V}

@[simp] lemma mem_family :
    A ∈ family G S ↔ A ⊆ S ∧ G.IsClique (A : Set V) := by simp [family]

@[simp] lemma mem_conflicts :
    u ∈ conflicts G S v ↔ u ∈ S ∧ u ≠ v ∧ ¬G.Adj v u := by simp [conflicts]

lemma flip (hv : v ∈ S) (hu : u ∈ conflicts G S v) : v ∈ conflicts G S u := by
  obtain ⟨_,hn,ha⟩ := mem_conflicts.mp hu
  exact mem_conflicts.mpr ⟨hv,hn.symm,fun h => ha h.symm⟩

lemma conflicts_sub : conflicts G S v ⊆ S.erase v :=
  fun _ h => mem_erase.mpr ⟨(mem_conflicts.mp h).2.1,(mem_conflicts.mp h).1⟩

lemma rest_sub : rest G S v ⊆ S := sdiff_subset.trans (erase_subset ..)

lemma rest_size (hv : v ∈ S) :
    #(rest G S v)+#(conflicts G S v)+1 = #S := by
  rw [rest,card_sdiff_add_card_eq_card conflicts_sub,card_erase_add_one hv]

lemma mono (G : SimpleGraph V) (sub : T ⊆ S) : num G T ≤ num G S := by
  apply card_le_card
  intro A h
  exact mem_family.mpr ⟨(mem_family.mp h).1.trans sub,(mem_family.mp h).2⟩

lemma trivial_bound (G : SimpleGraph V) (S : Finset V) : num G S ≤ 2^#S :=
  (card_le_card (filter_subset _ _)).trans (card_powerset S).le

lemma include_vertex (hv : v ∈ S) :
    #{A ∈ family G S | v ∈ A} = num G (rest G S v) := by
  refine card_bij' (fun A _ => A.erase v) (fun A _ => insert v A) ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨ha,hm⟩ := mem_filter.mp h
    obtain ⟨hs,hc⟩ := mem_family.mp ha
    refine mem_family.mpr ⟨?_,fun x hx y hy hne =>
      hc (erase_subset v A hx) (erase_subset v A hy) hne⟩
    intro u hu
    obtain ⟨hn,hi⟩ := mem_erase.mp hu
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn,hs hi⟩,fun h =>
      (mem_conflicts.mp h).2.2 (hc hm hi hn.symm)⟩
  · intro A h
    obtain ⟨hs,hc⟩ := mem_family.mp h
    have ok (u) (hu : u ∈ A) : G.Adj v u := by
      obtain ⟨he,hn⟩ := mem_sdiff.mp (hs hu)
      obtain ⟨hne,hi⟩ := mem_erase.mp he
      exact by_contra fun h => hn (mem_conflicts.mpr ⟨hi,hne,h⟩)
    refine mem_filter.mpr ⟨mem_family.mpr
      ⟨insert_subset_iff.mpr ⟨hv,hs.trans rest_sub⟩,?_⟩,mem_insert_self ..⟩
    intro x hx y hy hne
    rcases mem_insert.mp hx with rfl|hxa <;> rcases mem_insert.mp hy with rfl|hya
    · exact (hne rfl).elim
    · exact ok _ hya
    · exact (ok _ hxa).symm
    · exact hc hxa hya hne
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · intro A h
    exact erase_insert (fun hv => (mem_erase.mp (mem_sdiff.mp ((mem_family.mp h).1 hv)).1).1 rfl)

theorem split_count (G : SimpleGraph V) (hv : v ∈ S) :
    num G S = num G (S.erase v) + num G (rest G S v) := by
  have e : {A ∈ family G S | v ∉ A} = family G (S.erase v) := by
    ext A
    simp only [mem_filter,mem_family,subset_erase]
    tauto
  rw [←include_vertex hv]
  unfold num
  rw [←e,add_comm]
  exact (card_filter_add_card_filter_not _).symm

end CliqueCounts.Deletion
