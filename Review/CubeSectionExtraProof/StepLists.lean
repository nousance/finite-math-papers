module

public import Review.CubeSectionExtraProof.StepBridge
public import Review.CubeSectionExtraProof.Lists
public import Review.CubeSectionExtraProof.NoGraph

@[expose] public section
/-!
# The two lists of sizes, and the graphs that have them
-/
noncomputable section
namespace FiniteMath.Verification.CubeSectionSteps
open Finset Module
open CliqueCounts.Deletion (num family conflicts rest support)
open scoped Classical

theorem section_space {k a : ℕ} (h : a ∈ sizes k) :
    ∃ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)), finrank ℝ U = k + 1 ∧ (signs U).ncard = 2 * a := by
  obtain ⟨n,U,h1,h2⟩ := CubeSections.Signs.homogenize h
  exact ⟨n,U,h1,by rw [signs_card,h2]⟩

/-! ## Members of the lists -/

lemma mem_free {m a : ℕ} : a ∈ freeList (m+3) ↔ ∃ e < m+3, a = 2^(m+2) + 2^e := by
  constructor
  · intro h
    obtain ⟨F,hF,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp hF
    exact ⟨m+3-F,by omega,rfl⟩
  · rintro ⟨e,he,rfl⟩
    refine mem_image.mpr ⟨m+3-e,mem_Icc.mpr (by omega),?_⟩
    rw [show m+3-(m+3-e) = e by omega,show m+3-1 = m+2 by omega]

lemma mem_balanced {m a : ℕ} : a ∈ balancedList (m+3) ↔
    (∃ e < m+3, a = 3*2^m + 2^e) ∨ ∃ e < m+2, a = 3*2^m + 3*2^e := by
  constructor
  · intro h
    obtain ⟨⟨F,R⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hF,hR⟩ := mem_product.mp hp
    have hF := (mem_Icc.mp hF).2
    simp only [Nat.add_sub_cancel,mem_insert,mem_singleton] at hF hR ⊢
    rcases hR with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨m-F,by omega,by ring⟩
    · exact .inl ⟨m-F+1,by omega,by ring⟩
    · exact .inr ⟨m-F,by omega,by ring⟩
    · exact .inl ⟨m-F+2,by omega,by ring⟩
    · exact .inr ⟨m-F+1,by omega,by ring⟩
  · have mk (F R : ℕ) (hF : F ≤ m) (hR : R ∈ ({1,2,3,4,6} : Finset ℕ)) :
        3*2^m + R*2^(m-F) ∈ balancedList (m+3) :=
      mem_image.mpr ⟨(F,R),mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hF⟩,hR⟩,rfl⟩
    rintro (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · by_cases h : e ≤ m
      · have := mk (m-e) 1 (by omega) (by simp)
        rwa [show m-(m-e) = e by omega,one_mul] at this
      have : e = m+1 ∨ e = m+2 := by omega
      rcases this with rfl|rfl
      · convert mk 0 2 (by omega) (by simp) using 2
        rw [Nat.sub_zero]; ring
      · convert mk 0 4 (by omega) (by simp) using 2
        rw [Nat.sub_zero]; ring
    · by_cases h : e ≤ m
      · have := mk (m-e) 3 (by omega) (by simp)
        rwa [show m-(m-e) = e by omega] at this
      obtain rfl : e = m+1 := by omega
      convert mk 0 6 (by omega) (by simp) using 2
      rw [Nat.sub_zero]; ring

/-! ## Powers of two -/

lemma odd_part {a b i j : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (h : a*2^i = b*2^j) :
    a = b ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨by simpa using h,rfl⟩
    | succ j => rw [pow_zero,mul_one,pow_succ,← mul_assoc] at h; omega
  | succ i ih =>
    cases j with
    | zero => rw [pow_zero,mul_one,pow_succ,← mul_assoc] at h; omega
    | succ j =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc] at h
      obtain ⟨h1,h2⟩ := ih (j := j) (by omega)
      exact ⟨h1,by omega⟩

lemma pow_inj {i j : ℕ} (h : 2^i = 2^j) : i = j := Nat.pow_right_injective le_rfl h

lemma sum_two {i j e : ℕ} (h : 2^i + 2^j = 2^e ∨ 2^i + 2^j = 3*2^e) :
    j = i ∨ j = i+1 ∨ j+1 = i := by
  -- the larger power is at most twice the smaller one
  have key {i t : ℕ} (h : 2^i + 2^(i+t+2) = 2^e ∨ 2^i + 2^(i+t+2) = 3*2^e) : False := by
    have eq : 2^i + 2^(i+t+2) = (1+4*2^t)*2^i := by ring
    rw [eq] at h
    have p := Nat.two_pow_pos t
    have o : (1+4*2^t) % 2 = 1 := by omega
    rcases h with h|h
    · have := (odd_part (j := e) o (b := 1) rfl (by rw [one_mul]; exact h)).1
      omega
    · have := (odd_part o (b := 3) rfl h).1
      omega
  by_contra hn
  rcases lt_or_ge i j with lt|le
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show i+2 ≤ j by omega)
    rw [show i+2+t = i+t+2 by omega] at h
    exact key h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show j+2 ≤ i by omega)
    rw [show j+2+t = j+t+2 by omega,add_comm (2^(j+t+2))] at h
    exact key h

/-! ## Independent sets -/

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma sets_num (G : SimpleGraph V) : independentSets G = num Gᶜ univ := by
  unfold independentSets num
  rw [← Set.ncard_coe_finset]
  congr 1
  ext S
  simp [CliqueCounts.Deletion.mem_family]

omit [Fintype V] in
lemma num_edgeless {S : Finset V} (h : ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) : num Gᶜ S = 2^#S := by
  apply CliqueCounts.Deletion.num_free
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,u,hu⟩ := mem_filter.mp hv
  obtain ⟨hu,hne,hn⟩ := CliqueCounts.Deletion.mem_conflicts.mp hu
  rw [SimpleGraph.compl_adj,not_and,not_not] at hn
  exact h v hv u hu (hn hne.symm)

omit [Fintype V] in
lemma num_vertex [inst : DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    num Gᶜ S = num Gᶜ (S.erase v) + num Gᶜ ((S.erase v).filter fun u => ¬G.Adj v u) := by
  obtain rfl : inst = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [CliqueCounts.Deletion.split_count _ hv]
  congr 2
  ext u
  simp only [rest,mem_sdiff,mem_erase,CliqueCounts.Deletion.mem_conflicts,SimpleGraph.compl_adj,
    mem_filter]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨⟨h1,h2⟩,fun k => h3 ⟨h2,h1,fun h => h.2 k⟩⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨⟨h1,h2⟩,fun k => k.2.2 ⟨Ne.symm h1,h3⟩⟩

omit [Fintype V] in
/-- One edge. -/
lemma num_edge {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : G.Adj a b)
    (h : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (u = a ∧ v = b) ∨ (u = b ∧ v = a)) {t : ℕ} (ht : #S = t+2) :
    num Gᶜ S = 3*2^t := by
  have ne := hab.ne
  rw [num_vertex ha,num_edgeless,num_edgeless]
  · have e : ((S.erase a).filter fun u => ¬G.Adj a u) = (S.erase a).erase b := by
      ext u
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨fun k => h3 (k ▸ hab),h1,h2⟩
      · rintro ⟨h1,h2,h3⟩
        refine ⟨⟨h2,h3⟩,fun k => ?_⟩
        rcases h a ha u h3 k with k|k
        · exact h1 k.2
        · exact h2 k.2
    rw [e,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,ht]
    rw [show t+2-1-1 = t by omega,show t+2-1 = t+1 by omega,pow_succ]
    ring
  · intro u hu v hv k
    have hu := mem_erase.mp (mem_filter.mp hu).1
    have hv := mem_erase.mp (mem_filter.mp hv).1
    rcases h u hu.2 v hv.2 k with k|k
    · exact hu.1 k.1
    · exact hv.1 k.2
  · intro u hu v hv k
    have hu := mem_erase.mp hu
    have hv := mem_erase.mp hv
    rcases h u hu.2 v hv.2 k with k|k
    · exact hu.1 k.1
    · exact hv.1 k.2

lemma card_from (k a : ℕ) : #(univ.filter fun j : Fin k => a ≤ j.val) = k-a := by
  rw [← Nat.card_Ico,← card_image_of_injective _ Fin.val_injective]
  congr 1
  ext j
  simp only [mem_image,mem_filter,mem_univ,true_and,mem_Ico]
  exact ⟨fun ⟨i,h,e⟩ => e ▸ ⟨h,i.2⟩,fun h => ⟨⟨j,h.2⟩,h.1,rfl⟩⟩

theorem star_sets {k F : ℕ} (h₁ : 1 ≤ F) (h₂ : F ≤ k) :
    independentSets (star k F) = 2^(k-1) + 2^(k-F) := by
  have adj (i j : Fin k) : (star k F).Adj i j ↔
      i ≠ j ∧ ((i.val = 0 ∧ j.val < F) ∨ (j.val = 0 ∧ i.val < F)) := SimpleGraph.fromRel_adj _ _ _
  let z : Fin k := ⟨0,by omega⟩
  have out (i : Fin k) : i ≠ z ↔ i.val ≠ 0 := by rw [Ne,Fin.ext_iff]
  have no (S : Finset (Fin k)) (h : ∀ u ∈ S, u ≠ z) :
      ∀ u ∈ S, ∀ v ∈ S, ¬(star k F).Adj u v := by
    intro u hu v hv k
    have a := (out u).mp (h u hu)
    have b := (out v).mp (h v hv)
    have := ((adj u v).mp k).2
    omega
  rw [sets_num,num_vertex (mem_univ z),num_edgeless (no _ fun u hu => (mem_erase.mp hu).1),
    num_edgeless (no _ fun u hu => (mem_erase.mp (mem_filter.mp hu).1).1),
    card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin,← card_from k F]
  congr 3
  ext u
  simp only [mem_filter,mem_erase,mem_univ,and_true,true_and,adj,z,Ne,Fin.ext_iff]
  omega

theorem edge_sets {m e : ℕ} (he : e ≤ m) :
    independentSets (edgeGraph (m+3) e false) = 3*2^m + 3*2^e ∧
    independentSets (edgeGraph (m+3) e true) = 3*2^m + 2^e := by
  have adj (b : Bool) (i j : Fin (m+3)) : (edgeGraph (m+3) e b).Adj i j ↔ i ≠ j ∧
      ((i.val = 0 ∧ j.val = 1 ∨
        i.val = 2 ∧ (3 ≤ j.val ∧ j.val < m+3-e ∨ j.val < 2 ∧ b = true)) ∨
      (j.val = 0 ∧ i.val = 1 ∨
        j.val = 2 ∧ (3 ≤ i.val ∧ i.val < m+3-e ∨ i.val < 2 ∧ b = true))) :=
    SimpleGraph.fromRel_adj _ _ _
  let x : Fin (m+3) := ⟨0,by omega⟩
  let y : Fin (m+3) := ⟨1,by omega⟩
  let c : Fin (m+3) := ⟨2,by omega⟩
  have xy (b) : (edgeGraph (m+3) e b).Adj x y := by
    rw [adj]; simp [x,y]
  have one (b) (S : Finset (Fin (m+3))) (h : ∀ u ∈ S, u ≠ c) : ∀ u ∈ S, ∀ v ∈ S,
      (edgeGraph (m+3) e b).Adj u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro u hu v hv k
    have a := h u hu
    have b := h v hv
    have := ((adj _ u v).mp k).2
    simp only [x,y,c,Ne,Fin.ext_iff] at a b ⊢
    omega
  have first (b) : num (edgeGraph (m+3) e b)ᶜ (univ.erase c) = 3*2^m := by
    refine num_edge (a := x) (b := y) ?_ ?_ (xy b) (one b _ fun u hu => (mem_erase.mp hu).1) ?_
    · simp [x,c]
    · simp [y,c]
    · rw [card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin]
      omega
  constructor
  · rw [sets_num,num_vertex (mem_univ c),first]
    congr 1
    refine num_edge (a := x) (b := y) ?_ ?_ (xy _)
      (one _ _ fun u hu => (mem_erase.mp (mem_filter.mp hu).1).1) ?_
    · simp [adj,x,c]
    · simp [adj,y,c]
    · have eq : ((univ.erase c).filter fun u => ¬(edgeGraph (m+3) e false).Adj c u) =
          insert x (insert y (univ.filter fun j : Fin (m+3) => m+3-e ≤ j.val)) := by
        ext u
        simp only [mem_filter,mem_erase,mem_univ,and_true,true_and,adj,mem_insert,x,y,c,Ne,
          Fin.ext_iff,Bool.false_eq_true,and_false,or_false]
        omega
      rw [eq,card_insert_of_notMem,card_insert_of_notMem,card_from]
      · omega
      · simp only [y,mem_filter,mem_univ,true_and]; omega
      · simp only [x,y,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]; omega
  · rw [sets_num,num_vertex (mem_univ c),first]
    congr 1
    have eq : ((univ.erase c).filter fun u => ¬(edgeGraph (m+3) e true).Adj c u) =
        univ.filter fun j : Fin (m+3) => m+3-e ≤ j.val := by
      ext u
      simp only [mem_filter,mem_erase,mem_univ,and_true,true_and,adj,c,Ne,Fin.ext_iff]
      omega
    rw [eq,num_edgeless,card_from]
    · congr 1; omega
    · intro u hu v hv k
      have a := (mem_filter.mp hu).2
      have b := (mem_filter.mp hv).2
      have := ((adj _ u v).mp k).2
      omega

/-! ## The statements on the lists -/

private lemma rare {m a : ℕ} (h : a ∈ balancedList (m+3))
    (hn : ¬∃ e ≤ m, a = 3*2^m + 2^e ∨ a = 3*2^m + 3*2^e) :
    a ∈ ({3*2^m+2^(m+1),3*2^m+2^(m+2),3*2^m+3*2^(m+1)} : Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  rcases mem_balanced.mp h with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · have : ¬e ≤ m := fun k => hn ⟨e,k,.inl rfl⟩
    have : e = m+1 ∨ e = m+2 := by omega
    rcases this with rfl|rfl <;> simp
  · have : ¬e ≤ m := fun k => hn ⟨e,k,.inr rfl⟩
    obtain rfl : e = m+1 := by omega
    simp

theorem forms {k : ℕ} (hk : 3 ≤ k) :
    (∀ a ∈ balancedList k, ∃ e, a = 3 * 2^(k-3) + 2^e ∨ a = 3 * 2^(k-3) + 3 * 2^e) ∧
    (∀ e ≤ k - 3, 3 * 2^(k-3) + 2^e ∈ balancedList k ∧ 3 * 2^(k-3) + 3 * 2^e ∈ balancedList k) ∧
    #{a ∈ balancedList k | ¬∃ e ≤ k - 3, a = 3 * 2^(k-3) + 2^e ∨ a = 3 * 2^(k-3) + 3 * 2^e} ≤ 3 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  refine ⟨fun a ha => ?_,fun e he => ?_,?_⟩
  · rcases mem_balanced.mp ha with ⟨e,_,h⟩|⟨e,_,h⟩
    · exact ⟨e,.inl h⟩
    · exact ⟨e,.inr h⟩
  · exact ⟨mem_balanced.mpr (.inl ⟨e,by omega,rfl⟩),mem_balanced.mpr (.inr ⟨e,by omega,rfl⟩)⟩
  · exact (card_le_card fun a ha => rare (mem_filter.mp ha).1 (mem_filter.mp ha).2).trans
      card_le_three

theorem counts {k : ℕ} (hk : 3 ≤ k) :
    #(freeList k) = k ∧ #(balancedList k) = 2 * k - 1 ∧ #(freeList k ∩ balancedList k) ≤ 3 ∧
    (∀ α : ℝ, α ≤ 1/2 → ∀ a ∈ freeList k, α * 2^k ≤ a) ∧
    (∀ α : ℝ, α ≤ 3/8 → ∀ a ∈ balancedList k, α * 2^k ≤ a) ∧
    (freeList k : Set ℕ) ⊆ graphs k ∧ ((balancedList k : Set ℕ) \ graphs k).ncard ≤ 3 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have e : freeList (m+3) = (range (m+3)).image fun e => 2^(m+2)+2^e := by
      ext a
      rw [mem_free,mem_image]
      simp only [mem_range,eq_comm]
    rw [e,card_image_of_injective _ fun i j h => pow_inj (Nat.add_left_cancel h),card_range]
  · have e : balancedList (m+3) = ((range (m+3)).image fun e => 3*2^m+2^e) ∪
        (range (m+2)).image fun e => 3*2^m+3*2^e := by
      ext a
      rw [mem_balanced,mem_union,mem_image,mem_image]
      simp only [mem_range,eq_comm]
    rw [e,card_union_of_disjoint,
      card_image_of_injective _ fun i j h => pow_inj (Nat.add_left_cancel h),
      card_image_of_injective _ fun i j h => pow_inj (by
        have := Nat.add_left_cancel h
        simpa using this),card_range,card_range]
    · omega
    · rw [disjoint_left]
      intro a h1 h2
      obtain ⟨i,_,rfl⟩ := mem_image.mp h1
      obtain ⟨j,_,h⟩ := mem_image.mp h2
      have := (odd_part (a := 3) (b := 1) (i := j) (j := i) rfl rfl (by
        have := Nat.add_left_cancel h
        omega)).1
      omega
  · refine (card_le_card (t := {2^(m+2)+2^m,2^(m+2)+2^(m+1),2^(m+2)+2^(m-1)})
      fun a ha => ?_).trans card_le_three
    obtain ⟨h1,h2⟩ := mem_inter.mp ha
    obtain ⟨i,_,rfl⟩ := mem_free.mp h1
    have p : 2^(m+2) = 3*2^m+2^m := by ring
    have : ∃ e, 2^m+2^i = 2^e ∨ 2^m+2^i = 3*2^e := by
      rcases mem_balanced.mp h2 with ⟨e,_,h⟩|⟨e,_,h⟩
      · exact ⟨e,.inl (by omega)⟩
      · exact ⟨e,.inr (by omega)⟩
    obtain ⟨e,h⟩ := this
    simp only [mem_insert,mem_singleton]
    rcases sum_two h with rfl|rfl|h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (by rw [show m-1 = i by omega]))
  · intro α hα a ha
    obtain ⟨e,_,rfl⟩ := mem_free.mp ha
    have p : (0:ℝ) < 2^m := by positivity
    have q : (0:ℝ) < 2^e := by positivity
    push_cast
    rw [pow_add,pow_add]
    nlinarith
  · intro α hα a ha
    have p : (0:ℝ) < 2^m := by positivity
    have : 3*2^m ≤ a := by
      rcases mem_balanced.mp ha with ⟨e,_,rfl⟩|⟨e,_,rfl⟩ <;> exact Nat.le_add_right _ _
    have : (3:ℝ)*2^m ≤ a := by exact_mod_cast this
    rw [pow_add]
    nlinarith
  · intro a ha
    obtain ⟨F,hF,rfl⟩ := mem_image.mp (mem_coe.mp ha)
    have := mem_Icc.mp hF
    exact ⟨star (m+3) F,(star_sets this.1 this.2).symm⟩
  · rw [show ((balancedList (m+3) : Set ℕ) \ graphs (m+3)) =
      ((balancedList (m+3)).filter (· ∉ graphs (m+3)) : Finset ℕ) by ext a; simp,
      Set.ncard_coe_finset]
    refine (card_le_card fun a ha => ?_).trans (forms (k := m+3) (by omega)).2.2
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨h1,?_⟩
    rintro ⟨e,he,h⟩
    apply h2
    have g := edge_sets (m := m) (e := e) (by omega)
    rcases h with rfl|rfl
    · exact ⟨_,g.2.symm⟩
    · exact ⟨_,g.1.symm⟩

theorem linear_all {α : ℝ} (h : 5/16 < α) : ∃ C, ∀ k ≥ 3, ∃ E : Finset ℕ, #E ≤ C ∧
    ∀ a ∈ sizes k, α * 2^k ≤ a → a ∈ E ∨ a ∈ freeList k ∨ (α ≤ 3/8 ∧ a ∈ balancedList k) := by
  obtain ⟨C,hC⟩ := CubeSections.Signs.linear_list h
  refine ⟨C+4,fun k hk => ?_⟩
  obtain ⟨E,hE,all⟩ := hC k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  let D : Finset ℕ := insert (2^(m+2)+2^(m+3)) {3*2^m+2^(m+3),3*2^m+3*2^(m+2),3*2^m+3*2^(m+3)}
  refine ⟨E ∪ D,?_,fun a ha hd => ?_⟩
  · have := card_union_le E D
    have : #D ≤ 4 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three 1)
    omega
  have d (h : a ∈ D) : a ∈ E ∪ D := mem_union_right _ h
  rcases all a ⟨ha,hd⟩ with h|⟨e,he,h⟩|⟨hα,e,he,h⟩
  · exact .inl (mem_union_left _ h)
  · rw [show m+3-1 = m+2 by omega] at h
    rcases Nat.lt_or_ge e (m+3) with lt|ge
    · exact .inr (.inl (mem_free.mpr ⟨e,lt,h⟩))
    · obtain rfl : e = m+3 := by omega
      exact .inl (d (by simp [D,h]))
  · rw [Nat.add_sub_cancel] at h
    rcases h with h|h
    · rcases Nat.lt_or_ge e (m+3) with lt|ge
      · exact .inr (.inr ⟨hα,mem_balanced.mpr (.inl ⟨e,lt,h⟩)⟩)
      · obtain rfl : e = m+3 := by omega
        exact .inl (d (by simp [D,h]))
    · rcases Nat.lt_or_ge e (m+2) with lt|ge
      · exact .inr (.inr ⟨hα,mem_balanced.mpr (.inr ⟨e,lt,h⟩)⟩)
      · have : e = m+2 ∨ e = m+3 := by omega
        rcases this with rfl|rfl <;> exact .inl (d (by simp [D,h]))

end FiniteMath.Verification.CubeSectionSteps
end
