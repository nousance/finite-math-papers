module

public import Review.CubeSectionProof.CliqueFree
public import Review.CliqueCountProof.CliqueParts

@[expose] public section
/-!
# Graph counts from one and two attached vertices
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T : Finset V}

/-- A new vertex adjacent to exactly the members of `T`. -/
def attach (G : SimpleGraph V) (T : Finset V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | none,none => False
    | none,some v => v ∈ T
    | some v,none => v ∈ T
    | some u,some v => G.Adj u v
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x h => by
    cases x
    · exact h
    · exact G.loopless.irrefl _ h⟩

def meet (S T : Finset V) : Finset V := S ∩ T
def drop (S : Finset V) (v : V) : Finset V := S.erase v

lemma mem_meet {v : V} : v ∈ meet S T ↔ v ∈ S ∧ v ∈ T := mem_inter
lemma mem_drop {u v : V} : u ∈ drop S v ↔ u ≠ v ∧ u ∈ S := mem_erase

lemma split (G : SimpleGraph V) {v : V} (hv : v ∈ S) :
    num G S = num G (drop S v) + num G (rest G S v) := split_count G hv

lemma mem_rest {u v : V} : u ∈ rest G S v ↔ u ∈ S ∧ u ≠ v ∧ G.Adj v u := by
  simp only [rest,mem_sdiff,mem_erase,mem_conflicts]
  tauto

lemma meet_univ [Fintype V] : meet S univ = S := by ext; simp [mem_meet]
lemma univ_meet [Fintype V] : meet univ S = S := by ext; simp [mem_meet]

def ext (b : Bool) (S : Finset V) : Finset (Option V) := if b then insertNone S else S.map .some

lemma some_ext {b : Bool} {v : V} : some v ∈ ext b S ↔ v ∈ S := by
  unfold ext; split <;> simp

lemma none_ext {b : Bool} : none ∈ ext b S ↔ b = true := by
  unfold ext; split <;> rename_i h <;> simp [h]

lemma ext_inter {b b' : Bool} : meet (ext b S) (ext b' T) = ext (b && b') (meet S T) := by
  ext x
  cases x
  · rw [mem_meet,none_ext,none_ext,none_ext,Bool.and_eq_true]
  · rw [mem_meet,some_ext,some_ext,some_ext,mem_meet]

lemma ext_univ [Fintype V] : ext true (univ : Finset V) = univ := by
  ext x
  cases x
  · simp [none_ext]
  · simp [some_ext]

lemma num_some (S : Finset V) : num (attach G T) (S.map .some) = num G S := by
  symm
  apply card_bij (fun A _ => A.map .some)
  · intro A h
    obtain ⟨hs,hc⟩ := mem_family.mp h
    refine mem_family.mpr ⟨map_subset_map.mpr hs,?_⟩
    intro x hx y hy hn
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hc hu hv fun e => hn (congrArg _ e)
  · exact fun _ _ _ _ h => map_injective _ h
  · intro B h
    obtain ⟨hs,hc⟩ := mem_family.mp h
    obtain ⟨A,hA,rfl⟩ := subset_map_iff.mp hs
    refine ⟨A,mem_family.mpr ⟨hA,?_⟩,rfl⟩
    intro u hu v hv hn
    exact hc (mem_map_of_mem _ hu) (mem_map_of_mem _ hv) fun e => hn (Option.some.inj e)

/-- The count on a set with or without the new vertex. -/
lemma num_ext (b : Bool) (S : Finset V) :
    num (attach G T) (ext b S) = num G S + if b then num G (meet S T) else 0 := by
  cases b
  · simp [ext,num_some]
  have hn : none ∈ ext true S := none_ext.mpr rfl
  have e1 : drop (ext true S) none = S.map .some := by
    ext x; cases x <;> simp [mem_drop,some_ext]
  have e2 : rest (attach G T) (ext true S) none = (meet S T).map .some := by
    ext x
    cases x
    · simp [mem_rest]
    · rename_i v
      rw [mem_rest,some_ext]
      change v ∈ S ∧ _ ∧ v ∈ T ↔ _
      simp [mem_meet]
  rw [split _ hn,e1,e2,num_some,num_some,ite_eq_left rfl]

lemma num_univ [Fintype V] : num G univ = #(cliques G) := by
  unfold num
  congr 1

lemma num_mem [Fintype V] (G : SimpleGraph V) : num G univ ∈ spectrum (Fintype.card V) :=
  graph_mem G rfl num_univ.symm

theorem one_vertex [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    num G univ + num G T ∈ spectrum (Fintype.card V + 1) := by
  have h := num_mem (attach G T)
  rwa [← ext_univ,num_ext,univ_meet,ite_eq_left rfl,Fintype.card_option] at h

theorem two_vertices [Fintype V] (G : SimpleGraph V) (S T : Finset V) :
    num G univ + num G S + num G T + num G (meet S T) ∈ spectrum (Fintype.card V + 2) := by
  have h := num_mem (attach (attach G S) (ext true T))
  rw [← ext_univ,num_ext,univ_meet,ite_eq_left rfl,← ext_univ,num_ext,num_ext,univ_meet,
    ite_eq_left rfl,ite_eq_left rfl,Fintype.card_option,Fintype.card_option,show meet T S = meet S T by ext; simp [mem_meet,and_comm]] at h
  rwa [show num G univ + num G S + num G T + num G (meet S T) =
    num G univ + num G S + (num G T + num G (meet S T)) by omega]

/-- Compatible vertices, and with them one pair in conflict. -/
lemma num_top (S : Finset V) : num (⊤ : SimpleGraph V) S = 2^#S := by
  rw [← card_powerset]
  unfold num
  congr 1
  ext A
  rw [mem_family,mem_powerset]
  exact and_iff_left fun x _ y _ h => h

def flag (b : Bool) : ℕ := if b then 1 else 0

def pair (V : Type) [Fintype V] : SimpleGraph (Option (Option V)) :=
  attach (attach ⊤ univ) (ext false univ)

lemma num_pair [Fintype V] (p q : Bool) (S : Finset V) :
    num (pair V) (ext q (ext p S)) = (1+flag p+flag q)*2^#S := by
  rw [pair,num_ext,ext_inter,Bool.and_false,num_ext,num_ext,meet_univ,num_top]
  cases p <;> cases q <;> simp [flag] <;> ring

private lemma sets {f a b c : ℕ} (h : a+b+c ≤ f) :
    ∃ S T : Finset (Fin f), #S = a+c ∧ #T = b+c ∧ #(meet S T) = c := by
  let S := univ.filter fun i : Fin f => i.val < a+c
  let T := univ.filter fun i : Fin f => a ≤ i.val ∧ i.val < a+c+b
  have count (l u : ℕ) (hu : u ≤ f) : #(univ.filter fun i : Fin f => l ≤ i.val ∧ i.val < u) = u-l := by
    rw [← Nat.card_Ico,← card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [mem_map,mem_filter,mem_univ,true_and,mem_Ico,Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨i,h,rfl⟩; exact h,fun h => ⟨⟨x,by omega⟩,h,rfl⟩⟩
  refine ⟨S,T,?_,?_,?_⟩
  · have := count 0 (a+c) (by omega)
    simpa [S] using this
  · have := count a (a+c+b) (by omega)
    rw [show a+c+b-a = b+c by omega] at this
    exact this
  · have := count a (a+c) (by omega)
    rw [show a+c-a = c by omega] at this
    rw [← this]
    congr 1
    ext x
    simp only [S,T,mem_meet,mem_filter,mem_univ,true_and]
    omega

theorem star {f e : ℕ} (h : e ≤ f) : 2^f + 2^e ∈ spectrum (f+1) := by
  obtain ⟨S,_,hS,_⟩ := sets (f := f) (a := e) (b := 0) (c := 0) (by omega)
  have := one_vertex (⊤ : SimpleGraph (Fin f)) S
  rwa [num_top,num_top,card_univ,Fintype.card_fin,hS,add_zero] at this

theorem edgeless (f : ℕ) : 2^f ∈ spectrum f := by
  have := num_mem (⊤ : SimpleGraph (Fin f))
  rwa [num_top,card_univ,Fintype.card_fin] at this

/-- One vertex next to a pair in conflict. -/
theorem pair_star {f e : ℕ} (b : Bool) (h : e ≤ f) :
    3*2^f + (1+2*flag b)*2^e ∈ spectrum (f+3) := by
  obtain ⟨S,_,hS,_⟩ := sets (f := f) (a := e) (b := 0) (c := 0) (by omega)
  have := one_vertex (pair (Fin f)) (ext b (ext b S))
  rw [← ext_univ,← ext_univ,num_pair,num_pair,card_univ,Fintype.card_fin,hS,
    Fintype.card_option,Fintype.card_option,Fintype.card_fin] at this
  convert this using 1
  cases b <;> simp [flag]

theorem free_word {f a b c : ℕ} (h : a+b+c ≤ f) :
    2^f + 2^(a+c) + 2^(b+c) + 2^c ∈ spectrum (f+2) := by
  obtain ⟨S,T,hS,hT,hc⟩ := sets h
  have := two_vertices (⊤ : SimpleGraph (Fin f)) S T
  rwa [num_top,num_top,num_top,num_top,card_univ,Fintype.card_fin,hS,hT,hc] at this

theorem pair_word {f a b c : ℕ} (p q : Bool) (h : a+b+c ≤ f) :
    3*2^f + (1+2*flag p)*2^(a+c) + (1+2*flag q)*2^(b+c) + (1+2*flag (p && q))*2^c ∈
      spectrum (f+4) := by
  obtain ⟨S,T,hS,hT,hc⟩ := sets h
  have := two_vertices (pair (Fin f)) (ext p (ext p S)) (ext q (ext q T))
  rw [ext_inter,ext_inter,← ext_univ,← ext_univ,num_pair,num_pair,num_pair,num_pair,card_univ,
    Fintype.card_fin,hS,hT,hc,Fintype.card_option,Fintype.card_option,Fintype.card_fin] at this
  convert this using 1
  cases p <;> cases q <;> simp [flag]

end CliqueCounts.Deletion
