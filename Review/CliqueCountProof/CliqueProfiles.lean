module

public import Review.CliqueCountProof.CliqueLists
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
/-!
# Counting possible functions of the selected outside vertices

The medium class determines the group for each core vertex. Missing
small vertices are listed inside the group. This records intersections
of neighbourhoods, including intersections of several small lists.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V : Type*}

def omissions (G : SimpleGraph V) (U : Finset V) (x : V) : Finset V :=
  U.filter fun v => ¬ G.Adj x v

private lemma transpose (G : SimpleGraph V) (C U : Finset V) :
    ∑ x ∈ C, #(omissions G U x) = ∑ v ∈ U, #(missed G C v) := by
  simp only [omissions,missed,card_filter]
  exact sum_comm

def pattern (G : SimpleGraph V) (M : Finset V) (x : V) : ↥M.powerset :=
  ⟨omissions G M x,mem_powerset.mpr (filter_subset _ _)⟩

private lemma count_free (T S : Finset V) (A : V → Finset V) :
    #{x ∈ T | Disjoint S (A x)} = #T - (∑ x ∈ T, hit (A x)) S := by
  rw [Finset.sum_apply,card_filter]
  have eq : (∑ x ∈ T, if Disjoint S (A x) then 1 else 0) + (∑ x ∈ T, hit (A x) S) = #T := by
    rw [← sum_add_distrib]
    have term (x : V) : (if Disjoint S (A x) then 1 else 0) + hit (A x) S = 1 := by
      unfold hit
      split <;> simp
    simp_rw [term]
    simp
  omega

def readGroups (M : Finset V)
    (f : ↥M.powerset → ℕ × (Finset V → ℕ)) (S : Finset V) : ℕ :=
  ∑ p : ↥M.powerset, if Disjoint S (p : Finset V) then (f p).1 - (f p).2 S else 0

private lemma reconstruct (G : SimpleGraph V) (C M U S : Finset V) (hs : S ⊆ M ∪ U) :
    let T := fun p => C.filter fun x => pattern G M x = p
    readGroups M (fun p => (#(T p), ∑ x ∈ T p, hit (omissions G U x))) S =
      #(common G C S) := by
  intro T
  unfold readGroups
  rw [card_eq_sum_card_fiberwise (f := pattern G M) (s := common G C S) (t := univ)
    (by exact fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => ?_
  have ok (x : V) (hx : pattern G M x = p) :
      (∀ v ∈ S, G.Adj x v) ↔ Disjoint S (p : Finset V) ∧ Disjoint S (omissions G U x) := by
    subst p
    change _ ↔ Disjoint S (omissions G M x) ∧ _
    constructor
    · intro h
      exact ⟨disjoint_left.mpr fun v hv hm => (mem_filter.mp hm).2 (h v hv),
        disjoint_left.mpr fun v hv hu => (mem_filter.mp hu).2 (h v hv)⟩
    · rintro ⟨dm,du⟩ v hv
      by_contra hn
      rcases mem_union.mp (hs hv) with hm|hu
      · exact disjoint_left.mp dm hv (mem_filter.mpr ⟨hm,hn⟩)
      · exact disjoint_left.mp du hv (mem_filter.mpr ⟨hu,hn⟩)
  split
  next hd =>
    rw [← count_free]
    apply congrArg card
    ext x
    simp only [T,mem_filter,mem_common]
    exact ⟨fun h => ⟨⟨h.1.1,(ok x h.1.2).mpr ⟨hd,h.2⟩⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,((ok x h.2).mp h.1.2).2⟩⟩
  next hn =>
    symm
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun x hx hp => hn (((ok x hp).mp (mem_common.mp hx).2).1)

variable [Fintype V]

def profiles (X M : Finset V) (F : ℕ) : Finset (Finset V → ℕ) :=
  (groupCodes X (Fintype.card V) F ↥M.powerset).image (readGroups M)

theorem card_profiles (X M : Finset V) (F : ℕ) :
    #(profiles X M F) ≤ ((F+1)*(Fintype.card V+1))^(2^#M) * (#X*2+1)^F := by
  apply card_image_le.trans
  simpa only [Fintype.card_coe,card_powerset] using
    card_groupCodes X (Fintype.card V) F ↥M.powerset

theorem realize_profile (G : SimpleGraph V) (C X M U : Finset V) (F : ℕ) (hu : U ⊆ X)
    (cost : ∑ v ∈ U, #(missed G C v) ≤ F) :
    ∃ f ∈ profiles X M F, ∀ S ⊆ M ∪ U, f S = #(common G C S) := by
  let T := fun p => C.filter fun x => pattern G M x = p
  have hh : ∑ p, ∑ x ∈ T p, #(omissions G U x) ≤ F := by
    unfold T
    rw [sum_fiberwise,transpose]
    exact cost
  have enc := encode_groups X (Fintype.card V) F T (omissions G U)
    (fun _ _ _ => (filter_subset _ _).trans hu) (fun _ => card_le_univ _) hh
  exact ⟨_, mem_image.mpr ⟨_,enc,rfl⟩, fun S hs => reconstruct G C M U S hs⟩

end CliqueCounts
