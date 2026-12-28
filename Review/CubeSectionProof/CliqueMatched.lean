module

public import Review.CubeSectionProof.CliqueThree

@[expose] public section
/-!
# Pairing the exterior terms across one missing edge
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {C S W : Finset V} {p u x : V}

def part (G : SimpleGraph V) (C S : Finset V) :=
  if G.IsClique (S : Set V) then (2:ℕ)^#(common G C S) else 0

def pair (G : SimpleGraph V) (C : Finset V) (p : V) (S : Finset V) :=
  part G C S + part G C (insert p S)

lemma paired_sum (f : Finset V → ℕ) (hp : p ∈ W) :
    ∑ S ∈ W.powerset, f S =
      ∑ S ∈ (W.erase p).powerset, (f S + f (insert p S)) := by
  let A := (W.erase p).powerset
  have away (S) (h : S ∈ A) : p ∉ S :=
    fun he => notMem_erase _ _ (mem_powerset.mp h he)
  have hd : Disjoint A (A.image (insert p)) := by
    rw [disjoint_left]
    intro S hs hi
    obtain ⟨T,_,rfl⟩ := mem_image.mp hi
    exact away _ hs (mem_insert_self ..)
  have hi : Set.InjOn (fun S : Finset V => insert p S) A := by
    intro S hs T ht e
    simpa [erase_insert (away S hs),erase_insert (away T ht)] using congrArg (fun U => erase U p) e
  have he : W.powerset = A ∪ A.image (insert p) := by
    rw [←powerset_insert,insert_erase hp]
  rw [he,sum_union hd,sum_image hi,sum_add_distrib]

lemma common_insert (h : missed G C p = {u}) (S : Finset V) :
    common G C (insert p S) = (common G C S).erase u := by
  have e : common G C (insert p S) = common G C S \ missed G C p := by
    ext x
    simp only [mem_common,mem_sdiff,mem_missed,forall_mem_insert]
    tauto
  rw [e,h,sdiff_singleton_eq_erase]

lemma one (G : SimpleGraph V) (C S : Finset V) : Weight (part G C S) 1 := by
  unfold part
  split
  · exact power_weight _
  · exact zero_weight _

lemma blocked (h : missed G C p = {u}) (hx : x ∈ S)
    (hne : x ≠ p) (hb : ¬ (G.Adj p x ∧ G.Adj u x)) : Weight (pair G C p S) 1 := by
  by_cases hi : G.IsClique (insert p S : Finset V)
  · have ha : G.Adj p x := hi (mem_insert_self ..) (mem_insert_of_mem hx) hne.symm
    have hm : u ∉ common G C S := fun he => hb ⟨ha,(mem_common.mp he).2 x hx⟩
    have hs : G.IsClique (S : Set V) := fun a ax b bx ne =>
      hi (mem_insert_of_mem ax) (mem_insert_of_mem bx) ne
    rw [pair,part,part,ite_eq_left hs,ite_eq_left hi,common_insert h,erase_eq_of_notMem hm,
      ←mul_two,←pow_succ]
    exact power_weight _
  have hz : part G C (insert p S) = 0 := ite_eq_right hi
  rw [pair,hz,add_zero]
  exact one _ _ _

lemma divisible (h : missed G C p = {u})
    (good : ∀ x ∈ S, G.Adj p x ∧ G.Adj u x) : 3 ∣ pair G C p S := by
  have he : G.IsClique (insert p S : Finset V) ↔ G.IsClique (S : Set V) := by
    rw [coe_insert,SimpleGraph.isClique_insert]
    exact ⟨fun h => h.1,fun h => ⟨h,fun x hx _ => (good x hx).1⟩⟩
  have hm : u ∈ missed G C p := by simp [h]
  have hi : u ∈ common G C S :=
    mem_common.mpr ⟨(mem_missed.mp hm).1,fun x hx => (good x hx).2⟩
  rw [pair,part,part,common_insert h]
  by_cases hc : G.IsClique (S : Set V)
  · rw [ite_eq_left hc,ite_eq_left (he.mpr hc),←card_erase_add_one hi,pow_succ]
    exact ⟨2^#((common G C S).erase u),by ring⟩
  rw [ite_eq_right hc,ite_eq_right (mt he.mp hc),add_zero]
  exact dvd_zero _

lemma dichotomy (h : missed G C p = {u}) (hw : #W = 2) (hp : p ∉ W) :
    3 ∣ (∑ S ∈ W.powerset, pair G C p S) ∨
      Weight (∑ S ∈ W.powerset, pair G C p S) 6 := by
  by_cases good : ∀ x ∈ W, G.Adj p x ∧ G.Adj u x
  · exact .inl (dvd_sum fun _ hs => divisible h (fun _ hx => good _ (mem_powerset.mp hs hx)))
  push Not at good
  obtain ⟨x,hx,hb⟩ := good
  have hne : x ≠ p := by rintro rfl; contradiction
  right
  rw [paired_sum _ hx,sum_add_distrib]
  have e : #((W.erase x).powerset) = 2 := by rw [card_powerset,card_erase_of_mem hx,hw]; rfl
  have h1 := sum_weight (W.erase x).powerset (pair G C p) (n := 2)
    (fun _ _ => (one _ _ _).add (one _ _ _))
  have h2 := sum_weight (W.erase x).powerset (fun S => pair G C p (insert x S)) (n := 1)
    (fun _ _ => blocked h (mem_insert_self ..) hne (fun q => hb q.1 q.2))
  rw [e] at h1 h2
  exact h1.add h2

variable [Fintype V]

theorem paired_total (hc : G.IsClique (C : Set V)) (hp : p ∈ Cᶜ) :
    #(cliques G) = ∑ S ∈ (Cᶜ.erase p).powerset, pair G C p S := by
  have e : outside G C = (Cᶜ).powerset.filter fun S : Finset V => G.IsClique (S : Set V) := by
    ext S
    rw [mem_outside,mem_filter,mem_powerset]
    refine ⟨fun h => ⟨fun _ hx => mem_compl.mpr (disjoint_left.mp h.2 hx),h.1⟩,?_⟩
    exact fun h => ⟨h.2,disjoint_left.mpr fun _ hx => mem_compl.mp (h.1 hx)⟩
  rw [core_sum hc,e,sum_filter]
  exact paired_sum (part G C) hp

theorem graph_test {E : Finset ℕ} (hn : 5 ≤ Fintype.card V)
    (he : #(cliques G) = binarySum E) (big : 3*2^(Fintype.card V-4) < binarySum E)
    (hg : separatedFour E) (hw : 7 ≤ #E) : 3 ∣ binarySum E := by
  obtain ⟨C,hC,mx⟩ := exists_max_image (cliques G) card (card_pos.mp (pos_cliques G))
  have hc := mem_cliques.mp hC
  have h := big.trans_eq he.symm
  obtain ⟨size,exp⟩ := exterior hc mx hn h he hg (by omega)
  obtain ⟨p,hp,hs⟩ := misses_one hc mx hn h size exp
  obtain ⟨u,hu⟩ := card_eq_one.mp hs
  have w : #(Cᶜ.erase p) = 2 := by rw [card_erase_of_mem hp,size]
  have t := dichotomy hu w (notMem_erase _ _)
  rw [←paired_total hc hp,he] at t
  exact t.resolve_right fun hw' => (show 6 < #E by omega).not_ge hw'.count

end CliqueCounts.Triples
