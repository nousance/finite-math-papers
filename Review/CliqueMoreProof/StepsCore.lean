module

public import Review.CliqueMoreProof.StepsStatement
public import Review.CliqueCountProof.CliqueProgram

@[expose] public section
/-!
# Cliques that meet the further vertices of a core
-/
noncomputable section
namespace FiniteMath.Verification.CliqueSteps
open Finset
open scoped Classical

variable {C D X Y : Type}

/-- The same data in the form of the library. -/
def part (E : SimpleGraph X) (sees : C → X → Prop) : CliqueCounts.Part C X := ⟨E,sees⟩

lemma graph_part (E : SimpleGraph X) (sees : C → X → Prop) :
    withCore E sees = CliqueCounts.partGraph (part E sees) := by
  ext (a|x) (b|y) <;> rfl

lemma count_part [Fintype C] [Fintype X] (E : SimpleGraph X) (sees : C → X → Prop) :
    cliqueCount (withCore E sees) =
      #(CliqueCounts.cliques (CliqueCounts.partGraph (part E sees))) := by
  rw [graph_part]; rfl

/-- Filters are compared by their conditions, whatever the way to decide them. -/
lemma card_congr {T : Type} [Fintype T] {p q : T → Prop} {i : DecidablePred p} {j : DecidablePred q}
    (h : ∀ x, p x ↔ q x) : #(@filter T p i univ) = #(@filter T q j univ) := by
  congr 1; ext x; simp [h]

lemma contained_card {V : Type} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    #(CliqueCounts.contained G A) =
      #(univ.filter fun S : Finset V => G.IsClique (S : Set V) ∧ S ⊆ A) := by
  congr 1; ext S; simp

lemma split_count {V : Type} [Fintype V] (G : SimpleGraph V) (q : Finset V → Prop) :
    cliqueCount G = #(univ.filter fun S : Finset V => G.IsClique (S : Set V) ∧ q S) +
      #(univ.filter fun S : Finset V => G.IsClique (S : Set V) ∧ ¬q S) := by
  rw [cliqueCount,← card_filter_add_card_filter_not q,filter_filter,filter_filter]

theorem count_core [Fintype C] [Fintype X] (E : SimpleGraph X) (sees : C → X → Prop) :
    cliqueCount (withCore E sees) = 2^Fintype.card C + meeting E sees := by
  have h := CliqueCounts.complete_count (CliqueCounts.core_complete (part E sees))
  rw [CliqueCounts.card_core] at h
  rw [← h,split_count _ (fun S => ∃ x, Sum.inr x ∈ S),add_comm]
  refine congrArg₂ (·+·) ?_ (card_congr fun _ => Iff.rfl)
  rw [contained_card,← graph_part]
  refine card_congr fun S => and_congr_right fun _ => ?_
  constructor
  · rintro n (c|x) hx
    · exact CliqueCounts.inl_core c
    · exact (n ⟨x,hx⟩).elim
  · rintro s ⟨x,hx⟩
    exact CliqueCounts.inr_core x (s hx)

theorem apart_blocks (E : SimpleGraph X) (F : SimpleGraph Y)
    (sees : C → X → Prop) (sees' : C → Y → Prop) (S : Set (C ⊕ (X ⊕ Y)))
    (h : (withCore (E ⊕g F) fun c => Sum.elim (sees c) (sees' c)).IsClique S) :
    ¬((∃ x, Sum.inr (Sum.inl x) ∈ S) ∧ ∃ y, Sum.inr (Sum.inr y) ∈ S) := by
  rintro ⟨⟨x,hx⟩,y,hy⟩
  have := h hx hy (by simp)
  simp [withCore] at this

theorem add_blocks [Fintype C] [Fintype X] [Fintype Y] (E : SimpleGraph X) (F : SimpleGraph Y)
    (sees : C → X → Prop) (sees' : C → Y → Prop) :
    meeting (E ⊕g F) (fun c => Sum.elim (sees c) (sees' c)) = meeting E sees + meeting F sees' := by
  have e : withCore (E ⊕g F) (fun c => Sum.elim (sees c) (sees' c)) =
      CliqueCounts.partGraph (CliqueCounts.combine (part E sees) (part F sees')) := by
    ext (a|x|x) (b|y|y) <;> first | rfl | simp [withCore,CliqueCounts.partGraph,CliqueCounts.combine]
  have h := CliqueCounts.combine_count (part E sees) (part F sees')
  rw [← count_part,← count_part,count_core,count_core] at h
  have k := count_core (E ⊕g F) (fun c => Sum.elim (sees c) (sees' c))
  rw [e] at k
  change #(CliqueCounts.cliques _) = _ at k
  omega

theorem enlarge_core [Fintype C] [Fintype D] [Fintype X] (f : C ↪ D) (E : SimpleGraph X)
    (sees : C → X → Prop) :
    meeting E (fun d x => ∃ c, f c = d ∧ sees c x) = meeting E sees := by
  have h := CliqueCounts.enlarge_count (part E sees) f
  have k := count_part E (fun d x => ∃ c, f c = d ∧ sees c x)
  have e : part E (fun d x => ∃ c, f c = d ∧ sees c x) = CliqueCounts.enlarge (part E sees) f := rfl
  rw [e,count_core] at k
  rw [← k,← count_part,count_core] at h
  omega

/-- All cliques with a given set of further vertices. -/
theorem fibre [Fintype C] [Fintype X] (E : SimpleGraph X) (sees : C → X → Prop) (S : Finset X)
    (hS : E.IsClique (S : Set X)) :
    #(univ.filter fun T : Finset (C ⊕ X) =>
      (withCore E sees).IsClique (T : Set (C ⊕ X)) ∧ ∀ x, Sum.inr x ∈ T ↔ x ∈ S) =
      2^#(univ.filter fun c => ∀ x ∈ S, sees c x) := by
  rw [← card_powerset]
  symm
  apply card_bij (fun A _ => A.disjSum S)
  · intro A hA
    have hA := mem_powerset.mp hA
    refine mem_filter.mpr ⟨mem_univ _,?_,fun x => inr_mem_disjSum⟩
    rintro (c|x) hx (d|y) hy ne
    · exact fun e => ne (congrArg _ e)
    · exact (mem_filter.mp (hA (inl_mem_disjSum.mp hx))).2 y (inr_mem_disjSum.mp hy)
    · exact (mem_filter.mp (hA (inl_mem_disjSum.mp hy))).2 x (inr_mem_disjSum.mp hx)
    · exact hS (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy) (fun e => ne (congrArg _ e))
  · intro A _ B _ e
    ext c
    rw [← inl_mem_disjSum (t := S),e,inl_mem_disjSum]
  · intro T hT
    obtain ⟨_,clique,same⟩ := mem_filter.mp hT
    refine ⟨univ.filter fun c => Sum.inl c ∈ T,mem_powerset.mpr fun c hc => ?_,?_⟩
    · refine mem_filter.mpr ⟨mem_univ _,fun x hx => ?_⟩
      exact clique (mem_filter.mp hc).2 ((same x).mpr hx) (by simp)
    · ext (c|x)
      · simp
      · rw [inr_mem_disjSum,same]

theorem lone [Fintype C] [Fintype X] (sees : C → X → Prop) :
    meeting (⊥ : SimpleGraph X) sees = ∑ x, 2^#(univ.filter fun c => sees c x) := by
  have one (x : X) : 2^#(univ.filter fun c => sees c x) = #(univ.filter fun T : Finset (C ⊕ X) =>
      (withCore ⊥ sees).IsClique (T : Set (C ⊕ X)) ∧ ∀ y, Sum.inr y ∈ T ↔ y ∈ ({x} : Finset X)) := by
    rw [fibre _ _ _ (by simp)]
    simp
  simp_rw [one]
  rw [← card_biUnion]
  · unfold meeting
    congr 1
    ext T
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_singleton]
    constructor
    · rintro ⟨h,x,hx⟩
      refine ⟨x,h,fun y => ⟨fun hy => ?_,fun e => e ▸ hx⟩⟩
      by_contra ne
      have := h hy hx (by simpa using ne)
      simp [withCore] at this
    · rintro ⟨x,h,hx⟩
      exact ⟨h,x,(hx x).mpr rfl⟩
  · intro x _ y _ ne
    refine disjoint_left.mpr fun T hx hy => ne ?_
    have a := ((mem_filter.mp hx).2.2 x).mpr (mem_singleton_self x)
    exact mem_singleton.mp (((mem_filter.mp hy).2.2 x).mp a)

lemma meeting_le [Fintype C] [Fintype X] (E : SimpleGraph X) (sees : C → X → Prop) :
    meeting E sees ≤ 2^(Fintype.card C + Fintype.card X) := by
  have h : cliqueCount (withCore E sees) ≤ _ := CliqueCounts.trivial_bound (withCore E sees)
  rw [Fintype.card_sum,count_core] at h
  exact (Nat.le_add_left _ _).trans h

end FiniteMath.Verification.CliqueSteps
end
