module

public import Review.CliqueTopologyProof.WalkShortSound
public import Review.CliqueTopologyProof.SmallSets
public import Review.CliqueTopologyProof.Doubling

@[expose] public section

/-! # The sizes from the shorter walk

A graph with a vertex that is adjacent to all others has twice a clique count for one vertex less. The shorter
walk finds the other graphs. So the large sizes for `n+1` points follow from those for `n` points and the walk. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueMore CliqueCounts CliqueTopology.Walk
open scoped Classical

variable {V : Type}

/-- A vertex adjacent to all others doubles the number of cliques. -/
theorem top_vertex [Fintype V] {G : SimpleGraph V} {v : V} (h : ∀ w, w ≠ v → G.Adj v w) {n : ℕ}
    (hn : Fintype.card V = n+1) : ∃ k ∈ spectrum n, #(cliques G) = k*2 := by
  have hc : G.IsClique (({v} : Finset V) : Set V) := by simp
  have h1 : ∀ S ∈ outside G {v}, 2^#(common G {v} S) = 2 := by
    intro S hS
    have h2 : common G {v} S = {v} := by
      refine Subset.antisymm common_sub fun x hx => mem_common.mpr ⟨hx, fun y hy => ?_⟩
      have h3 := disjoint_singleton_right.mp (mem_outside.mp hS).2
      rw [mem_singleton.mp hx]
      exact h y fun e => h3 (e ▸ hy)
    rw [h2, card_singleton, pow_one]
  have e : #(cliques (G.comap (Subtype.val : {w : V // w ≠ v} → V))) = #(outside G {v}) := by
    refine card_bij (fun S _ => S.map (Function.Embedding.subtype _)) ?_ (fun _ _ _ _ e => map_injective _ e) ?_
    · intro S hS
      refine mem_outside.mpr ⟨?_, disjoint_singleton_right.mpr fun h => ?_⟩
      · intro x hx y hy hne
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact mem_cliques.mp hS ha hb fun e => hne (by rw [e])
      · obtain ⟨a, _, ha⟩ := mem_map.mp h
        exact a.2 ha
    · intro T hT
      obtain ⟨h1, h2⟩ := mem_outside.mp hT
      have h2 := disjoint_singleton_right.mp h2
      refine ⟨univ.filter fun a => a.val ∈ T, mem_cliques.mpr ?_, ?_⟩
      · intro a ha b hb hne
        exact h1 (mem_filter.mp ha).2 (mem_filter.mp hb).2 fun e => hne (Subtype.ext e)
      · ext x
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists]
        exact ⟨by rintro ⟨a, _, h3, rfl⟩; exact h3, fun h3 => ⟨x, fun e => h2 (e ▸ h3), h3, rfl⟩⟩
  refine ⟨_, CliqueCounts.graph_mem (G.comap (Subtype.val : {w : V // w ≠ v} → V)) ?_ rfl, ?_⟩
  · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn, Nat.add_sub_cancel]
  · rw [core_sum hc, sum_const_nat h1, e]

/-- All clique counts on `n` vertices from `f` on are in the list. -/
def Upper (n f : ℕ) (M : List ℕ) : Prop := ∀ k ∈ spectrum n, f ≤ k → k ∈ M

/-- What a complete list of the sizes says about the large ones. -/
theorem Exact.upper {n f c : ℕ} {M : List ℕ} (e : Exact n f c) (hM : increasing f M = true) (hc : f-(n+1)+M.length = c)
    (has : ∀ k ∈ sizes n f M, Has n k) : Upper n f M := by
  obtain ⟨inc, nod⟩ := increasing_spec hM
  have nd : (sizes n f M).Nodup := by
    rw [sizes, List.nodup_append]
    refine ⟨List.nodup_range', nod, fun a ha b hb e => ?_⟩
    have := inc b hb
    rw [List.mem_range'_1] at ha
    omega
  have h1 : (sizes n f M).toFinset ⊆ spectrum n := by
    intro k hk
    have h2 := has k (List.mem_toFinset.mp hk)
    have h3 : k ∈ T₀ n := by rw [T₀_eq]; exact h2
    exact mem_coe.mp (T₀_sub n h3)
  have h2 := eq_of_subset_of_card_le h1 (by
    rw [e.card.2, List.toFinset_card_of_nodup nd, sizes, List.length_append, List.length_range', hc])
  intro k hk hfk
  rw [← h2, List.mem_toFinset, mem_sizes] at hk
  exact hk.resolve_left fun h => absurd h.2 (by omega)

/-- Twice a number below `f'` or in `M'` is below `f` or in `M`. -/
def doubled (f f' : ℕ) (M' M : List ℕ) : Bool :=
  force (digits M) fun N => (List.range f' ++ M').all fun k => Nat.blt (k*2) f || N.testBit (k*2)

lemma doubled_spec {f f' k : ℕ} {M' M : List ℕ} (h : doubled f f' M' M = true) (hk : k < f' ∨ k ∈ M') (hf : f ≤ k*2) :
    k*2 ∈ M := by
  rw [doubled, force_eq] at h
  have h1 := List.all_eq_true.mp h k (List.mem_append.mpr (hk.imp List.mem_range.mpr id))
  rw [Bool.or_eq_true, Nat.blt_eq] at h1
  exact digits_test (h1.resolve_left (by omega))

/-- One vertex more, with the shorter walk. -/
theorem upper_short {n f f' b K : ℕ} {M' M : List ℕ} (h' : Upper n f' M') (hd : doubled f f' M' M = true)
    (fine : Fine K b (n+1) f M []) : Upper (n+1) f M := by
  intro k hk hfk
  obtain ⟨G, rfl⟩ := mem_spectrum.mp hk
  by_cases h : ∃ v, ∀ w, w ≠ v → G.Adj v w
  · obtain ⟨v, h⟩ := h
    obtain ⟨k, hk, e⟩ := top_vertex h (Fintype.card_fin _)
    rw [e] at hfk ⊢
    refine doubled_spec hd ?_ hfk
    rcases Nat.lt_or_ge k f' with h1 | h1
    · exact .inl h1
    · exact .inr (h' k hk h1)
  · push Not at h
    obtain ⟨C, L, w, e⟩ := whole_exists (Fintype.card_fin _) h hfk
    have h1 := fine Gᶜ C L w (fun i p hp => absurd hp (by simp))
    rw [e, Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h1
    exact digits_test h1

/-- As `exact_upper`, but one clique count `z` is not a number of open sets. -/
theorem exact_but {n f c z : ℕ} {L : List ℕ} (hn : 1 ≤ n) (hf : n < f) (hz : f < z) (hL : increasing f L = true)
    (hc : f-(n+1)+L.length = c) (has : ∀ k ∈ sizes n f L, Has n k) (h : Upper n f (z :: L)) (mem : z ∈ spectrum n)
    (out : z ∉ T n) : (spectrum n : Set ℕ) \ T₀ n = {z} ∧ T n = T₀ n ∪ Set.Icc 2 n ∧
      ((T₀ n).ncard = c ∧ #(spectrum n) = c+1) ∧ sInf {k | 2 ≤ k ∧ k ∉ T n} = f := by
  obtain ⟨inc, nod⟩ := increasing_spec hL
  have sup : ∀ k ∈ T₀ n, k ∈ T n := fun k hk => T_sup hn (.inl hk)
  have h2 : ∀ k ∈ sizes n f L, k ∈ T₀ n := by
    intro k hk
    rw [T₀_eq]; exact has k hk
  have h1 : ∀ k ∈ spectrum n, k = z ∨ k ∈ sizes n f L := by
    intro k hk
    rw [mem_sizes]
    rcases Nat.lt_or_ge k f with hl | hl
    · exact .inr (.inl ⟨spectrum_ge hk, hl⟩)
    · exact (List.mem_cons.mp (h k hk hl)).imp id .inr
  have hz' : z ∉ sizes n f L := fun h => out (sup z (h2 z h))
  have e1 : T₀ n = {k | k ∈ sizes n f L} := by
    refine Set.Subset.antisymm (fun k hk => ?_) h2
    rcases h1 k (mem_coe.mp (T₀_sub n hk)) with rfl | h3
    · exact absurd (sup k hk) out
    · exact h3
  have e2 : (spectrum n : Set ℕ) = insert z {k | k ∈ sizes n f L} := by
    refine Set.Subset.antisymm h1 ?_
    rintro k (rfl | hk)
    · exact mem
    · exact T₀_sub n (h2 k hk)
  have e3 : T n = T₀ n ∪ Set.Icc 2 n := by
    apply Set.Subset.antisymm
    · intro k hk
      rcases T_sub hn hk with h3 | h3
      · rw [e2] at h3
        rcases h3 with rfl | h3
        · exact absurd hk out
        · exact .inl (e1 ▸ h3)
      · exact .inr h3
    · exact fun y hy => T_sup hn (hy.imp id fun h => ⟨h.1, h.2.trans (Nat.le_succ n)⟩)
  have nd : (sizes n f L).Nodup := by
    rw [sizes, List.nodup_append]
    refine ⟨List.nodup_range', nod, fun a ha b hb e => ?_⟩
    have := inc b hb
    rw [List.mem_range'_1] at ha
    omega
  have c1 : #(sizes n f L).toFinset = c := by
    rw [List.toFinset_card_of_nodup nd, sizes, List.length_append, List.length_range', hc]
  have e4 : T₀ n = ((sizes n f L).toFinset : Set ℕ) := by rw [e1]; ext y; simp
  have e5 : spectrum n = insert z (sizes n f L).toFinset := by
    apply coe_injective; rw [e2, coe_insert]; congr 1; ext y; simp
  refine ⟨?_, e3, ⟨?_, ?_⟩, ?_⟩
  · rw [e2, e1]
    ext k
    constructor
    · rintro ⟨rfl | h3, h4⟩
      · rfl
      · exact absurd h3 h4
    · rintro rfl
      exact ⟨.inl rfl, hz'⟩
  · rw [e4, Set.ncard_coe_finset, c1]
  · rw [e5, card_insert_of_notMem (by simpa using hz'), c1]
  · refine IsLeast.csInf_eq ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [e3, e1]
      rintro (h3 | h3)
      · rcases mem_sizes.mp h3 with h3 | h3
        · omega
        · exact lt_irrefl _ (inc f h3)
      · exact absurd h3.2 (by omega)
    · rintro k ⟨h3, h4⟩
      by_contra! h5
      apply h4
      rw [e3, e1]
      rcases Nat.lt_or_ge n k with h6 | h6
      · exact .inl (mem_sizes.mpr (.inl ⟨h6, h5⟩))
      · exact .inr ⟨h3, h6⟩

end CliqueTopology
