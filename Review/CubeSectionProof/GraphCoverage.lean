module

public import Review.CubeSectionProof.CutCoverage
public import Review.CliqueCountProof.CliqueParts

@[expose] public section
/-!
# Coverage functions from graphs

Complete both sides. A core vertex of type T misses exactly T on the
other side. Choosing S outside the core removes the union of all types
meeting S. The complement of this graph is bipartite.
-/
noncomputable section
namespace CubeSections.Cuts
open Finset CliqueCounts
open scoped Classical

variable {V Y : Type} [Fintype V] [Fintype Y]

private def side (Y : Type) (S : Finset V) : Finset (Y ⊕ V) := S.map Function.Embedding.inr

private lemma faces (P : Part Y V) (hp : P.edges = ⊤) :
    outside (partGraph P) (core Y V) = univ.image (side Y) := by
  ext S
  rw [mem_outside,mem_image]
  constructor
  · rintro ⟨_,hd⟩
    let T := univ.filter fun i => Sum.inr i ∈ S
    refine ⟨T,mem_univ _,?_⟩
    ext x
    cases x with
    | inl x =>
      have hi := disjoint_right.mp hd (inl_core x)
      simp [side,hi]
    | inr y =>
      exact (mem_map' (Function.Embedding.inr : V ↪ Y ⊕ V)).trans
        (by simp [T])
  · rintro ⟨T,_,rfl⟩
    constructor
    · intro x hx y hy h
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := mem_map.mp hy
      change P.edges.Adj a b
      rw [hp]
      exact fun he => h (congrArg _ he)
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact inr_core _

private lemma extensions [DecidableEq V] (P : Part Y V) (S : Finset V) :
    #(common (partGraph P) (core Y V) (side Y S)) =
      ∑ y, if ∀ i ∈ S, P.link y i then 1 else 0 := by
  rw [← card_filter]
  symm
  apply card_bij (fun y _ => Sum.inl y)
  · intro y hy
    refine mem_common.mpr ⟨inl_core _,fun i hi => ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hy).2 x hx
  · exact fun _ _ _ _ h => Sum.inl.inj h
  · intro z hz
    obtain ⟨hc,hz⟩ := mem_common.mp hz
    obtain ⟨y,_,rfl⟩ := mem_map.mp hc
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,fun i hi =>
      hz (.inr i) (mem_map.mpr ⟨i,hi,rfl⟩)⟩,rfl⟩

omit [Fintype V] in
private lemma side_inj (Y : Type) : Function.Injective (side (V := V) Y) :=
  map_injective _

private lemma decompose (P : Part Y V) (hp : P.edges = ⊤) :
    #(cliques (partGraph P)) =
      ∑ S, 2^#(common (partGraph P) (core _ _) (side _ S)) := by
  rw [core_sum (core_complete P),faces P hp,sum_image (side_inj _).injOn]

variable [DecidableEq V]

private abbrev Blocks (w : Finset V → ℕ) (r : ℕ) :=
  (Σ T : Finset V, Fin (w T)) ⊕ Fin r

private def graphPart (w : Finset V → ℕ) (r : ℕ) : Part (Blocks w r) V where
  edges := ⊤
  link
    | .inl t, i => i ∉ t.1
    | .inr _, _ => True

private lemma extension_count (w : Finset V → ℕ) (r : ℕ) (S : Finset V) :
    #(common (partGraph (graphPart w r)) (core _ _) (side _ S)) + coverage w S =
      (∑ T, w T) + r := by
  rw [extensions,Fintype.sum_sum_type,Fintype.sum_sigma]
  have h (T : Finset V) :
      (∑ i : Fin (w T), if ∀ x ∈ S, (graphPart w r).link (.inl ⟨T,i⟩) x then 1 else 0)
        + (if Disjoint T S then 0 else w T) = w T := by
    by_cases he : Disjoint T S
    · have ht (i : Fin (w T)) : ∀ x ∈ S, (graphPart w r).link (.inl ⟨T,i⟩) x :=
        fun _ hx => disjoint_right.mp he hx
      rw [ite_eq_left he,add_zero]
      calc
        _ = ∑ _ : Fin (w T), 1 := sum_congr rfl fun i _ => ite_eq_left (ht i)
        _ = w T := by simp
    · obtain ⟨x,hx,hs⟩ := not_disjoint_iff.mp he
      have ht (i : Fin (w T)) : ¬∀ x ∈ S, (graphPart w r).link (.inl ⟨T,i⟩) x :=
        fun g => g x hs hx
      simp [ht,he]
  have rest : (∑ i : Fin r, if ∀ x ∈ S, (graphPart w r).link (.inr i) x then 1 else 0) = r := by
    simp [graphPart]
  rw [rest,add_right_comm,coverage,← sum_add_distrib]
  exact congrArg (· + r) (sum_congr rfl fun T _ => h T)

theorem graph_coverage (w : Finset V → ℕ) {m : ℕ} (hm : (∑ T, w T) ≤ m) :
    (∑ S, 2^(m-coverage w S)) ∈ spectrum (Fintype.card V + m) := by
  let r := m - ∑ T, w T
  let P := graphPart w r
  have size : (∑ T, w T) + r = m := Nat.add_sub_of_le hm
  apply graph_mem (partGraph P)
  · have h : Fintype.card (Blocks w r) = m := by
      simp only [Blocks,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,size]
    rw [Fintype.card_sum,h,add_comm]
  rw [decompose P rfl]
  refine sum_congr rfl fun S _ => ?_
  have h := (extension_count w r S).trans size
  exact congrArg ((2:ℕ)^·) (Nat.eq_sub_of_add_eq h)

end CubeSections.Cuts
