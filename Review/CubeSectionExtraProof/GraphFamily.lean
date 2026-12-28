module

public import Review.CubeSectionExtraProof.SectionFamily
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section
/-!
# Dense independent-set counts as a described family

The controls meet every edge. All other vertices are adjacent only to controls.
-/
noncomputable section
namespace CubeSections.Quasi
open Finset
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W]

/-- The independent sets of a graph. -/
def indep (G : SimpleGraph V) : Finset (Finset V) := univ.filter fun x => G.IsIndepSet (x : Set V)

lemma mem_indep {G : SimpleGraph V} {x : Finset V} :
    x ∈ indep G ↔ ∀ i ∈ x, ∀ j ∈ x, ¬G.Adj i j := by
  simp only [indep,mem_filter,mem_univ,true_and,SimpleGraph.IsIndepSet,Set.Pairwise,mem_coe]
  constructor
  · intro h i hi j hj a
    exact h hi hj a.ne a
  · intro h i hi j hj _
    exact h i hi j hj

lemma indep_equiv (e : V ≃ W) (G : SimpleGraph V) :
    #(indep G) = #(indep (G.comap e.symm)) := by
  refine card_equiv e.finsetCongr fun x => ?_
  simp only [mem_indep,SimpleGraph.comap_adj,Equiv.finsetCongr_apply,mem_map_equiv]
  exact ⟨fun h i hi j hj => h _ hi _ hj,fun h i hi j hj => by
    simpa using h (e i) (by simpa) (e j) (by simpa)⟩

lemma indep_spectrum {k : ℕ} (G : SimpleGraph V) (h : Fintype.card V = k) :
    #(indep G) ∈ CliqueCounts.spectrum k := by
  rw [indep_equiv (Fintype.equivFinOfCardEq h)]
  refine CliqueCounts.mem_spectrum.mpr ⟨(G.comap (Fintype.equivFinOfCardEq h).symm)ᶜ,?_⟩
  congr 1
  ext x
  simp [indep]

lemma spectrum_indep {k q : ℕ} (h : q ∈ CliqueCounts.spectrum k) :
    ∃ G : SimpleGraph (Fin k), q = #(indep G) := by
  obtain ⟨G,rfl⟩ := CliqueCounts.mem_spectrum.mp h
  refine ⟨Gᶜ,?_⟩
  congr 1
  ext x
  simp [indep]

private def Free (G : SimpleGraph V) (s : Finset V) : Prop := ∀ i ∈ s, ∀ j ∈ s, ¬G.Adj i j

/-- Independent sets of the controls. -/
def graphSets (h : ℕ) : Set (Finset (Finset (Fin h))) :=
  {Φ | ∃ G : SimpleGraph (Fin h), Φ = indep G}

/-- The types of a vertex adjacent only to controls. -/
def graphKinds (h : ℕ) : Set (Kind h) :=
  {τ | ∃ A : Finset (Fin h), τ = kind (fun _ => True) (fun x => ∀ c ∈ x, c ∉ A)}

variable {h : ℕ} {I : Type} [Fintype I]

private def link (G : SimpleGraph (Fin h ⊕ I)) (i : I) : Kind h :=
  kind (fun _ => True) (fun x => ∀ c ∈ x, c ∉ univ.filter fun c => G.Adj (.inl c) (.inr i))

private lemma link_count (G : SimpleGraph (Fin h ⊕ I)) (hG : ∀ i j, ¬G.Adj (.inr i) (.inr j)) :
    #(indep G) = ∑ x ∈ indep (G.comap Sum.inl), ∏ i, (link G i x : ℕ) := by
  have e : indep G = univ.filter (Free G) := by
    ext x; simp [mem_indep,Free]
  have e' : indep (G.comap Sum.inl) = univ.filter (Free (G.comap Sum.inl)) := by
    ext x; simp [mem_indep,Free]
  rw [e,count_sum,e',sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have key (y : Finset I) : Free G (x.disjSum y) ↔ Free (G.comap Sum.inl) x ∧
      ((∀ i ∈ y, ∀ c ∈ x, c ∉ univ.filter fun c => G.Adj (.inl c) (.inr i)) ∧
        ∀ i ∉ y, True) := by
    constructor
    · intro hh
      refine ⟨fun i hi j hj => hh _ (inl_mem_disjSum.mpr hi) _ (inl_mem_disjSum.mpr hj),
        fun i hi c hc hn => ?_,fun _ _ => trivial⟩
      exact hh _ (inl_mem_disjSum.mpr hc) _ (inr_mem_disjSum.mpr hi) (mem_filter.mp hn).2
    · rintro ⟨h1,h2,-⟩ (i|i) hi (j|j) hj a
      · exact h1 i (inl_mem_disjSum.mp hi) j (inl_mem_disjSum.mp hj) a
      · exact h2 j (inr_mem_disjSum.mp hj) i (inl_mem_disjSum.mp hi) (mem_filter.mpr ⟨mem_univ _,a⟩)
      · exact h2 i (inr_mem_disjSum.mp hi) j (inl_mem_disjSum.mp hj)
          (mem_filter.mpr ⟨mem_univ _,a.symm⟩)
      · exact hG i j a
  simp only [key]
  split
  next hx =>
    simp only [hx,implies_true,true_and]
    have := free_product (fun _ : I => True)
      (fun i => ∀ c ∈ x, c ∉ univ.filter fun c => G.Adj (.inl c) (.inr i))
    simp only [implies_true] at this
    rw [this]
    refine prod_congr rfl fun i _ => ?_
    simp [link,kind]
  next hx => simp [hx]

/-- Dense counts have few controls. -/
theorem graph_down {M k q : ℕ} (hq : q ∈ CliqueCounts.spectrum k) (hM : 2^k ≤ M*q) :
    q ∈ family (headLimit M) graphSets graphKinds k := by
  obtain ⟨G,rfl⟩ := spectrum_indep hq
  let a (p : Fin k × Fin k) (i : Fin k) : ℝ :=
    if G.Adj p.1 p.2 ∧ (i = p.1 ∨ i = p.2) then 1 else 0
  have row (i j : Fin k) (x : Finset (Fin k)) (hij : G.Adj i j) :
      ∑ l ∈ x, a (i,j) l = (if i ∈ x then 1 else 0) + if j ∈ x then 1 else 0 := by
    have : ∀ l ∈ x, a (i,j) l = (if l = i then 1 else 0) + if l = j then 1 else 0 := by
      intro l _
      unfold a
      simp only [hij,true_and]
      by_cases h1 : l = i
      · subst h1; simp [hij.ne]
      · simp [h1]
    rw [sum_congr rfl this,sum_add_distrib]
    simp
  have e : indep G = solutions univ a 0 := by
    rw [solutions_filter]
    ext x
    rw [mem_indep,mem_filter]
    simp only [mem_univ,true_and,accepts,Pi.zero_apply,zero_add,Prod.forall]
    refine forall_congr' fun i => ?_
    constructor
    · intro hh j
      by_cases hij : G.Adj i j
      · rw [row i j x hij]
        unfold bit
        by_cases hi : i ∈ x
        · have hj : j ∉ x := fun hj => hh hi j hj hij
          simp [hi,hj]
        · by_cases hj : j ∈ x <;> simp [hi,hj]
      · left; exact sum_eq_zero fun l _ => ite_eq_right fun h => hij h.1
    · intro hh hi j hj hij
      have := hh j
      rw [row i j x hij,ite_eq_left hi,ite_eq_left hj] at this
      unfold bit at this
      norm_num at this
  obtain ⟨X,_,hX,single⟩ := bounded_head a univ 0 (by
    rw [card_univ,Fintype.card_fin,← e]; exact hM)
  let I' := {i // i ∉ X}
  let t : Fin k ≃ Fin #X ⊕ I' :=
    (Equiv.sumCompl (· ∈ X)).symm.trans (Equiv.sumCongr X.equivFin (Equiv.refl _))
  have tr (i : I') : t.symm (.inr i) = i.val := by
    simp only [t,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.symm_symm]
    rfl
  have hG (i j : I') : ¬(G.comap t.symm).Adj (.inr i) (.inr j) := by
    rw [SimpleGraph.comap_adj,tr,tr]
    intro hij
    refine hij.ne (card_le_one.mp (single (i.val,j.val)) _ ?_ _ ?_)
    · exact mem_support.mpr ⟨by simpa using i.property,by simp [a,hij]⟩
    · exact mem_support.mpr ⟨by simpa using j.property,by simp [a,hij]⟩
  rw [indep_equiv t,link_count _ hG,group]
  have card : #X + Fintype.card I' = k := by
    have := Fintype.card_congr t
    rwa [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,eq_comm] at this
  refine ⟨#X,hX,_,⟨_,rfl⟩,_,?_,?_,rfl⟩
  · intro τ hτ
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hτ)
    exact ⟨_,(mem_filter.mp hi).2.symm⟩
  · rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _,card_univ]
    exact card

theorem graph_up {H k q : ℕ} (h : q ∈ family H graphSets graphKinds k) :
    q ∈ CliqueCounts.spectrum k := by
  obtain ⟨h,_,Φ,⟨G₀,rfl⟩,μ,hμ,rfl,rfl⟩ := h
  let I := Σ τ : Kind h, Fin (μ τ)
  have each (i : I) : i.1 ∈ graphKinds h := hμ i.1 (by have := i.2.isLt; omega)
  choose A e using each
  let G : SimpleGraph (Fin h ⊕ I) :=
    { Adj := fun x y => match x, y with
        | .inl c, .inl d => G₀.Adj c d
        | .inl c, .inr i => c ∈ A i
        | .inr i, .inl c => c ∈ A i
        | .inr _, .inr _ => False
      symm := ⟨by rintro (c|i) (d|j) h; exacts [G₀.adj_symm h,h,h,h]⟩
      loopless := ⟨by rintro (c|i) h; exacts [G₀.loopless.irrefl c h,h]⟩ }
  have s1 : G.comap Sum.inl = G₀ := by ext c d; rfl
  have s2 (i : I) : link G i = i.1 := by
    refine Eq.trans ?_ (e i).symm
    unfold link
    congr 1
    ext x
    have : ∀ c, G.Adj (.inl c) (.inr i) ↔ c ∈ A i := fun _ => Iff.rfl
    simp [this]
  have eq : #(indep G) = weight (indep G₀) μ := by
    rw [link_count G fun _ _ h => h,s1]
    unfold weight
    refine sum_congr rfl fun x _ => ?_
    simp only [s2]
    rw [Fintype.prod_sigma]
    simp
  rw [← eq]
  apply indep_spectrum
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
  simp

/-- The number of dense counts of graphs is eventually quasi-polynomial. -/
theorem graphs_quasi {α : ℝ} (hα : 0 < α) : IsQuasi fun k => ((graphTail k α).ncard : ℚ) := by
  obtain ⟨M,hM⟩ := exists_nat_ge (1/α)
  have hM : 1 ≤ M*α := (div_le_iff₀ hα).mp hM
  refine family_quasi (H := headLimit M) (𝓕 := graphSets) (𝓖 := graphKinds) (α := α)
    (fun k => (linear_finite k α).subset (graph_subset k α)) fun k n => ?_
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨graph_down h ?_,hn⟩
    have : (2:ℝ)^k ≤ M*n := by
      have h2 : (0:ℝ) ≤ 2^k := by positivity
      calc
        (2:ℝ)^k ≤ (M*α)*2^k := le_mul_of_one_le_left h2 hM
        _ = M*(α*2^k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
    exact_mod_cast this
  · rintro ⟨h,hn⟩
    exact ⟨graph_up h,hn⟩

/-- An isolated vertex doubles the count. -/
lemma isolated {k q : ℕ} (h : q ∈ CliqueCounts.spectrum k) : q*2 ∈ CliqueCounts.spectrum (k+1) := by
  obtain ⟨G,rfl⟩ := spectrum_indep h
  let G' : SimpleGraph (Fin k ⊕ Fin 1) :=
    { Adj := fun x y => ∃ c d, x = .inl c ∧ y = .inl d ∧ G.Adj c d
      symm := ⟨by rintro _ _ ⟨c,d,h1,h2,h⟩; exact ⟨d,c,h2,h1,h.symm⟩⟩
      loopless := ⟨by rintro _ ⟨c,d,rfl,h2,h⟩; exact h.ne (Sum.inl.inj h2)⟩ }
  have none : ∀ i j, ¬G'.Adj (.inr i) (.inr j) := by simp [G']
  have eq : #(indep G') = #(indep G)*2 := by
    rw [link_count G' none]
    have : G'.comap Sum.inl = G := by ext c d; simp [G']
    rw [this,card_eq_sum_ones,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp [link,kind,G']
  rw [← eq]
  exact indep_spectrum _ (by simp)

theorem graphs_mono (α : ℝ) : Monotone fun k => (graphTail k α).ncard := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [← Set.ncard_image_of_injective (graphTail k α) (f := fun n => n*2)
    (fun a b h => Nat.eq_of_mul_eq_mul_right two_pos h)]
  refine Set.ncard_le_ncard ?_ ((linear_finite _ α).subset (graph_subset _ α))
  rintro _ ⟨n,⟨h,hn⟩,rfl⟩
  refine ⟨isolated h,?_⟩
  simp only
  rw [pow_succ,← mul_assoc]
  push_cast
  linarith

end CubeSections.Quasi
