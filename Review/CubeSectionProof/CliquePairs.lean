module

public import Review.CubeSectionProof.CliqueScatter

@[expose] public section
/-!
# The smallest pair detects whether all four pairs give double digits
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {C S U : Finset V} {p u : V}

def groupBits (G : SimpleGraph V) (C : Finset V) (p u : V) (S : Finset V) :=
  let a := #(common G C S)
  if G.IsClique (insert p S : Finset V) then
    if u ∈ common G C S then ({a-1,a} : Finset ℕ) else {a+1}
  else {a}

lemma group_value (hu : missed G C p = {u}) (hs : G.IsClique (S : Set V)) :
    pair G C p S = binarySum (groupBits G C p u S) := by
  unfold pair part groupBits
  rw [ite_eq_left hs,common_insert hu]
  by_cases h : G.IsClique (insert p S : Finset V)
  · simp only [ite_eq_left h]
    by_cases hm : u ∈ common G C S
    · have hpos := card_pos.mpr (show (common G C S).Nonempty from ⟨u,hm⟩)
      have hn : #(common G C S)-1 ∉ ({#(common G C S)} : Finset ℕ) := by
        rw [mem_singleton]; omega
      rw [ite_eq_left hm,card_erase_of_mem hm,binarySum,sum_insert hn,sum_singleton,add_comm]
    · rw [ite_eq_right hm,erase_eq_of_notMem hm,←mul_two,←pow_succ]
      simp [binarySum]
  · simp only [ite_eq_right h,binarySum,sum_singleton,add_zero]

lemma double (hu : missed G C p = {u}) (hs : G.IsClique (S : Set V)) (hp : p ∉ S) :
    1 < #(groupBits G C p u S) ↔ ∀ x ∈ S, G.Adj p x ∧ G.Adj u x := by
  have hm : u ∈ missed G C p := by rw [hu]; simp
  have he : 1 < #(groupBits G C p u S) ↔
      G.IsClique (insert p S : Finset V) ∧ u ∈ common G C S := by
    unfold groupBits
    dsimp only
    split
    next h =>
      split
      next h' =>
        have hpos := card_pos.mpr (show (common G C S).Nonempty from ⟨u,h'⟩)
        rw [card_insert_of_notMem (by rw [mem_singleton]; omega),card_singleton]
        exact iff_of_true (by decide) ⟨h,h'⟩
      next h' => simp [h']
    next h => exact iff_of_false (by simp) (fun z => h z.1)
  rw [he,coe_insert,SimpleGraph.isClique_insert,mem_common]
  refine ⟨fun h x hx => ⟨h.1.2 x hx (fun e => hp (e ▸ hx)),h.2.2 x hx⟩,?_⟩
  intro h
  exact ⟨⟨hs,fun _ hx _ => (h _ hx).1⟩,(mem_missed.mp hm).1,fun _ hx => (h _ hx).2⟩

lemma near {i : ℕ} (h : i ∈ groupBits G C p u S) :
    i ≤ #(common G C S)+1 ∧ #(common G C S) ≤ i+1 := by
  unfold groupBits at h
  dsimp only at h
  split at h
  · split at h
    · simp only [mem_insert,mem_singleton] at h
      omega
    rw [mem_singleton] at h
    omega
  rw [mem_singleton] at h
  omega

lemma nonempty (G : SimpleGraph V) (C : Finset V) (p u : V) (S : Finset V) :
    (groupBits G C p u S).Nonempty := by
  unfold groupBits
  dsimp only
  split
  · split <;> simp
  simp

lemma far (h : Apart G C U) (p u : V) :
    (U.powerset : Set (Finset V)).PairwiseDisjoint (groupBits G C p u) := by
  intro S hs T ht hn
  apply disjoint_left.mpr
  intro i hi hi'
  have := h S (mem_powerset.mp hs) T (mem_powerset.mp ht) hn
  have := near hi
  have := near hi'
  omega

def startsDouble (E : Finset ℕ) := ∃ z ∈ E, z+1 ∈ E ∧ ∀ i ∈ E, z ≤ i

lemma first (h : Apart G C U) (p u : V)
    (hd : startsDouble (U.powerset.biUnion (groupBits G C p u))) :
    1 < #(groupBits G C p u U) := by
  obtain ⟨z,hz,hz',min⟩ := hd
  obtain ⟨a,ha⟩ := nonempty G C p u U
  have hlow := min a (mem_biUnion.mpr ⟨U,mem_powerset.mpr Subset.rfl,ha⟩)
  have key (i : ℕ) (hi : i ∈ U.powerset.biUnion (groupBits G C p u)) (le : i ≤ z+1) :
      i ∈ groupBits G C p u U := by
    obtain ⟨S,hs,hm⟩ := mem_biUnion.mp hi
    by_cases he : S = U
    · exact he ▸ hm
    have sub := mem_powerset.mp hs
    have hx := card_le_card (common_anti (G := G) (C := C) sub)
    have := h S sub U Subset.rfl he
    have := near ha
    have := near hm
    omega
  exact one_lt_card.mpr ⟨z,key z hz (by omega),z+1,key _ hz' le_rfl,by omega⟩

variable [Fintype V] {E : Finset ℕ}

theorem eight (hc : G.IsClique (C : Set V)) (he : #(cliques G) = binarySum E)
    (hg : separatedFour E) (hw : #(Cᶜ) = 3) (hp : p ∈ Cᶜ) (hu : missed G C p = {u})
    (hd : startsDouble E) : 8 ≤ #E := by
  let U := Cᶜ.erase p
  obtain ⟨hU,apart⟩ := scatter hc he hg hw hp hu
  have sub (S : Finset V) (hs : S ⊆ U) : G.IsClique (S : Set V) :=
    fun _ hx _ hy ne => hU (hs hx) (hs hy) ne
  have hu' : E = U.powerset.biUnion (groupBits G C p u) := by
    apply Digits.unique
    rw [←he,paired_total hc hp,binarySum,sum_biUnion (far apart p u)]
    exact sum_congr rfl fun S hs => group_value hu (sub S (mem_powerset.mp hs))
  rw [hu'] at hd ⊢
  have good := (double hu hU (notMem_erase _ _)).mp (first apart p u hd)
  rw [card_biUnion (far apart p u)]
  have hw' : #(U.powerset) = 4 := by unfold U; rw [card_powerset,card_erase_of_mem hp,hw]; rfl
  calc
    _ = ∑ _ ∈ U.powerset, 2 := by rw [sum_const,hw']; rfl
    _ ≤ _ := by
      refine sum_le_sum fun S hs => ?_
      have hS := mem_powerset.mp hs
      exact (double hu (sub S hS) (fun hx => notMem_erase _ _ (hS hx))).mpr
        (fun x hx => good x (hS hx))

theorem graph_bottom (hn : 5 ≤ Fintype.card V)
    (he : #(cliques G) = binarySum E) (big : 3*2^(Fintype.card V-4) < binarySum E)
    (hg : separatedFour E) (hw : 5 ≤ #E) (hd : startsDouble E) : 8 ≤ #E := by
  obtain ⟨C,hC,mx⟩ := exists_max_image (cliques G) card (card_pos.mp (pos_cliques G))
  have hc := mem_cliques.mp hC
  have h := big.trans_eq he.symm
  obtain ⟨size,exp⟩ := exterior hc mx hn h he hg hw
  obtain ⟨p,hp,hs⟩ := misses_one hc mx hn h size exp
  obtain ⟨u,hu⟩ := card_eq_one.mp hs
  exact eight hc he hg size hp hu hd

end CliqueCounts.Triples
