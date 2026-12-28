module

public import Review.CubeSectionProof.CliqueMatched

@[expose] public section
/-!
# Four separated digits also separate the four pairs
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

open Rigidity
variable {V : Type*} {G : SimpleGraph V} {C S : Finset V} {p u : V}

lemma remove_one (h : missed G C p = {u}) (T : Finset V) :
    #(common G C T) ≤ #(common G C (T.erase p)) ∧
    #(common G C (T.erase p)) ≤ #(common G C T)+1 := by
  refine ⟨card_le_card (common_anti (erase_subset ..)),?_⟩
  by_cases hp : p ∈ T
  · have e := common_insert h (T.erase p)
    rw [insert_erase hp] at e
    rw [e]
    by_cases hu : u ∈ common G C (T.erase p)
    · exact (card_erase_add_one hu).ge
    rw [erase_eq_of_notMem hu]
    omega
  rw [erase_eq_of_notMem hp]
  omega

def Apart (G : SimpleGraph V) (C U : Finset V) :=
  ∀ S ⊆ U, ∀ T ⊆ U, S ≠ T →
    #(common G C S) + 4 < #(common G C T) ∨ #(common G C T) + 4 < #(common G C S)

variable [Fintype V] {E : Finset ℕ}

theorem scatter (hc : G.IsClique (C : Set V)) (he : #(cliques G) = binarySum E)
    (hg : separatedFour E) (hw : #(Cᶜ) = 3) (hp : p ∈ Cᶜ) (hu : missed G C p = {u}) :
    G.IsClique (Cᶜ.erase p : Finset V) ∧ Apart G C (Cᶜ.erase p) := by
  obtain ⟨A,sub,ha,gap⟩ := hg
  let U := Cᶜ.erase p
  rw [core_sum hc] at he
  obtain ⟨r,hr⟩ := Digits.representatives (outside_bound G C) he
  let s := fun i => (r i).erase p
  have incl (i) (hi : i ∈ A) : s i ⊆ U := by
    have h := outside_subset (hr i (sub hi)).1
    exact fun _ hj => mem_erase.mpr ⟨(mem_erase.mp hj).1,h (mem_erase.mp hj).2⟩
  have near (i) (hi : i ∈ A) :
      #(common G C (s i)) ≤ i+1 ∧ i ≤ #(common G C (s i))+3 := by
    have x := hr i (sub hi)
    have y := remove_one hu (r i)
    unfold s
    omega
  have far (i) (hi : i ∈ A) (j) (hj : j ∈ A) (lt : i < j) :
      #(common G C (s i))+4 < #(common G C (s j)) := by
    have := gap i hi j hj lt
    have := near i hi
    have := near j hj
    omega
  have inj : Set.InjOn s A := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · have z := far i hi j hj h
      rw [eq] at z
      omega
    · exact h
    · have z := far j hj i hi h
      rw [eq] at z
      omega
  have all : A.image s = U.powerset := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i hi => mem_powerset.mpr (incl _ hi)
    rw [card_image_of_injOn inj,ha,card_powerset,show #U = 2 by
      unfold U; rw [card_erase_of_mem hp,hw]]
    decide
  have onto (S) (hs : S ⊆ U) : ∃ i ∈ A, s i = S :=
    mem_image.mp (all.symm ▸ mem_powerset.mpr hs)
  constructor
  · obtain ⟨i,hi,h⟩ := onto U Subset.rfl
    have hs : U ⊆ r i := h ▸ erase_subset _ _
    have cl := (mem_outside.mp (hr i (sub hi)).1).1
    exact fun _ hx _ hy ne => cl (hs hx) (hs hy) ne
  intro S hS T hT hn
  obtain ⟨i,hi,rfl⟩ := onto S hS
  obtain ⟨j,hj,rfl⟩ := onto T hT
  rcases lt_trichotomy i j with h|h|h
  · exact .inl (far _ hi _ hj h)
  · exact (hn (congrArg s h)).elim
  · exact .inr (far _ hj _ hi h)

end CliqueCounts.Triples
