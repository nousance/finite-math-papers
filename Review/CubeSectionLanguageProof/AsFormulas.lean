module

public import Review.CubeSectionLanguageProof.LangCounts
public import Review.CubeSectionExtraProof.Tests

@[expose] public section

/-! # Lemma 11.1 and the densities of the tests

An assignment of values in `ZMod 2` is the set of its ones, so a system of tests is a system of affine tests
in the sense of the library (`CubeSections.solutions`). There, positive counts are sizes of linear
sections (`linear_of_pos`), and every section is a system of tests in independent coordinates
(`project`, `coordinates`). A clause with at most two literals says that the number of literals that
hold is at least one, which is a test. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

/-! ## Assignments as sets -/

section Bits

variable {I : Type} [Fintype I]

/-- The set of ones of an assignment. -/
def bits : (I → ZMod 2) ≃ Finset I where
  toFun x := {i | x i = 1}
  invFun S i := if i ∈ S then 1 else 0
  left_inv x := by
    funext i
    rcases zmod2_cases (x i) with h | h <;> simp [h]
  right_inv S := by ext i; simp

theorem mem_bits (x : I → ZMod 2) (i : I) : i ∈ bits x ↔ x i = 1 := by simp [bits]

theorem sum_bits (x : I → ZMod 2) (a : I → ℝ) : ∑ i ∈ bits x, a i = ∑ i, a i * ((x i).val : ℝ) := by
  have : bits x = univ.filter fun i => x i = 1 := rfl
  rw [this, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases (x i) with h | h <;> simp [h, v0, v1]

theorem count_tests {J : Type} (a : J → I → ℝ) (b : J → ℝ) (s : Finset (I → ZMod 2))
    (hs : ∀ x, x ∈ s ↔ ∀ j, b j + ∑ i, a j i * ((x i).val : ℝ) = 0 ∨
      b j + ∑ i, a j i * ((x i).val : ℝ) = 1) :
    #s = #(_root_.CubeSections.solutions univ a b) := by
  refine card_equiv bits fun x => ?_
  rw [hs]
  simp only [_root_.CubeSections.mem_solutions, subset_univ,
    true_and, _root_.CubeSections.accepts, _root_.CubeSections.bit, sum_bits]

end Bits

/-- `counts_of_type` for a set of solutions given by its members. -/
theorem counts_of_mem {L : Set Relation} {Ω ι : Type} [Fintype Ω] [Fintype ι] {n : ℕ}
    (hn : Fintype.card Ω = n) (rel : ι → Relation) (hrel : ∀ t, rel t ∈ L)
    (var : ∀ t, Fin (rel t).arity → Ω) (s : Finset (Ω → ZMod 2))
    (hs : ∀ x, x ∈ s ↔ ∀ t, (fun i => x (var t i)) ∈ (rel t).tuples) : #s ∈ counts L n := by
  have h := counts_of_type hn rel hrel var
  convert h using 2
  ext x
  rw [hs, mem_filter]
  simp

theorem mem_solutions {k : ℕ} (φ : Formula k) (x : Fin k → ZMod 2) :
    x ∈ φ.solutions ↔ ∀ j, (fun i => x (φ.var j i)) ∈ (φ.rel j).tuples :=
  mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-! ## Systems of tests are sections -/

theorem count_sizes {k c : ℕ} (hc : c ∈ counts tests k) : c ∈ linearSizes k ∪ {0} := by
  obtain ⟨φ, hφ, rfl⟩ := hc
  choose c₀ co hco using hφ
  let a : Fin φ.size → Fin k → ℝ := fun j u => ∑ i, if φ.var j i = u then co j i else 0
  have hval : ∀ j (x : Fin k → ZMod 2), ∑ u, a j u * ((x u).val : ℝ) =
      ∑ i, co j i * ((x (φ.var j i)).val : ℝ) := by
    intro j x
    simp only [a, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [count_tests a c₀ φ.solutions fun x => by
    rw [mem_solutions]
    simp only [hval]
    exact forall_congr' fun j => by rw [hco j]; rfl]
  have h := _root_.CubeSections.of_affine a c₀
  rw [Fintype.card_fin] at h
  rcases Nat.eq_zero_or_pos #(_root_.CubeSections.solutions univ a c₀) with h0 | h0
  · exact Or.inr h0
  · exact Or.inl (_root_.CubeSections.linear_of_pos h h0)

/-! ## Sections are systems of tests -/

theorem sizes_count {k q : ℕ} (hk : 1 ≤ k) (hq : q ∈ linearSizes k) : q ∈ counts tests k := by
  obtain ⟨n, V, hV, rfl⟩ := hq
  obtain ⟨I, _, coord, e, he, hI⟩ := _root_.CubeSections.project V
  obtain ⟨a, b, eq⟩ := _root_.CubeSections.coordinates V 0 coord e he
  have h0 : {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1} = _root_.CubeSections.sectionPoints V 0 := by
    ext x; simp [_root_.CubeSections.sectionPoints]
  rw [h0, eq, ← count_tests a b (univ.filter fun x => ∀ j, b j + ∑ i, a j i * ((x i).val : ℝ) = 0 ∨
      b j + ∑ i, a j i * ((x i).val : ℝ) = 1) fun x => by simp]
  have hIk : Fintype.card I = k := hI.trans hV
  let g : Fin k ≃ I := (Fintype.equivFinOfCardEq hIk).symm
  let rel : Fin n → Relation := fun j => ⟨k, hk,
    {x | b j + ∑ i, a j (g i) * ((x i).val : ℝ) = 0 ∨ b j + ∑ i, a j (g i) * ((x i).val : ℝ) = 1}⟩
  refine counts_of_mem (L := tests) hIk rel (fun j => ⟨b j, fun i => a j (g i), rfl⟩) (fun _ i => g i) _
    fun x => ?_
  rw [mem_filter, and_iff_right (mem_univ _)]
  refine forall_congr' fun j => ?_
  have : ∑ i, a j i * ((x i).val : ℝ) = ∑ i, a j (g i) * ((x (g i)).val : ℝ) :=
    (Equiv.sum_comp g fun i => a j i * ((x i).val : ℝ)).symm
  rw [this]
  exact Iff.rfl

theorem zero_count {k : ℕ} (hk : 1 ≤ k) : 0 ∈ counts tests k := by
  rw [← card_empty (α := Fin k → ZMod 2)]
  refine counts_of_mem (L := tests) (Fintype.card_fin k)
    (fun _ : Unit => (⟨1, le_rfl, {x | (2:ℝ) + ∑ i, (0:ℝ) * ((x i).val : ℝ) = 0 ∨
      (2:ℝ) + ∑ i, (0:ℝ) * ((x i).val : ℝ) = 1}⟩ : Relation)) (fun _ => ⟨2, fun _ => 0, rfl⟩)
    (fun _ _ => ⟨0, hk⟩) ∅ fun x => ⟨fun h => absurd h (notMem_empty x), fun h => ?_⟩
  have := h ()
  simp only [Set.mem_ofPred_eq, zero_mul, sum_const_zero] at this
  norm_num at this

/-! ## Clauses with at most two literals -/

theorem clause_test {R : Relation} (hR : R ∈ clauses2) : R ∈ tests := by
  obtain ⟨h2, ξ, hξ⟩ := hR
  refine ⟨2 - ∑ i, ((ξ i).val : ℝ), fun i => -(1 - 2 * ((ξ i).val : ℝ)), ?_⟩
  rw [hξ]
  ext x
  let d : ℕ := #{i | x i ≠ ξ i}
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have hd : (2 - ∑ i, ((ξ i).val : ℝ)) + ∑ i, -(1 - 2 * ((ξ i).val : ℝ)) * ((x i).val : ℝ) = 2 - d := by
    have : (d:ℝ) = ∑ i, (((ξ i).val : ℝ) + (1 - 2 * ((ξ i).val : ℝ)) * ((x i).val : ℝ)) := by
      simp only [d, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases zmod2_cases (x i) with h | h <;> rcases zmod2_cases (ξ i) with h' | h' <;>
        rw [h, h'] <;> norm_num [v0, v1]
    rw [this, sum_add_distrib]
    simp only [neg_mul, sum_neg_distrib]
    ring
  have hle : d ≤ 2 := (card_le_univ _).trans (by simpa using h2)
  have hne : x ∈ ({ξ}ᶜ : Set _) ↔ 1 ≤ d := by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
      filter_eq_empty_iff, funext_iff]
    simp
  rw [hne, Set.mem_ofPred_eq, hd]
  constructor
  · intro h
    have : d = 1 ∨ d = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  · intro h
    by_contra h0
    have : d = 0 := by omega
    rw [this] at h
    norm_num at h

theorem counts_mono {L L' : Set Relation} (h : L ⊆ L') (k : ℕ) : counts L k ⊆ counts L' k := by
  rintro c ⟨φ, hφ, rfl⟩
  exact ⟨φ, fun j => h (hφ j), rfl⟩

/-! ## Graphs -/

/-- Lemma 11.1, second sentence. -/
theorem graph_formula_proof {k m : ℕ} (G : SimpleGraph (Fin k)) (e : Fin m → Fin k × Fin k)
    (he : ∀ u v, G.Adj u v ↔ ∃ j, e j = (u, v) ∨ e j = (v, u)) :
    {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard = #(edgeFormula e).solutions := by
  have h1 : {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))} =
      ((univ.filter fun S : Finset (Fin k) => G.IsIndepSet (S : Set (Fin k)) : Finset _) : Set _) := by
    ext S; simp
  rw [h1, Set.ncard_coe_finset]
  symm
  refine card_equiv bits fun x => ?_
  rw [mem_solutions, mem_filter, and_iff_right (mem_univ _)]
  have hc : ∀ j : Fin m, (fun i => x ((![(e j).1, (e j).2] : Fin 2 → Fin k) i)) ∈ nand2.tuples ↔
      ¬ (x (e j).1 = 1 ∧ x (e j).2 = 1) := by
    intro j
    show _ ∉ ({![1,1]} : Set (Fin 2 → ZMod 2)) ↔ _
    rw [Set.mem_singleton_iff, not_iff_not, funext_iff, Fin.forall_fin_two]
    exact Iff.rfl
  constructor
  · intro h u hu v hv _ huv
    have hu' := (mem_bits x u).1 hu
    have hv' := (mem_bits x v).1 hv
    obtain ⟨j, hj | hj⟩ := (he u v).1 huv
    · exact (hc j).1 (h j) (by rw [hj]; exact ⟨hu', hv'⟩)
    · exact (hc j).1 (h j) (by rw [hj]; exact ⟨hv', hu'⟩)
  · intro h j
    refine (hc j).2 fun ⟨hu, hv⟩ => ?_
    have hadj : G.Adj (e j).1 (e j).2 := (he _ _).2 ⟨j, Or.inl rfl⟩
    exact h ((mem_bits x _).2 hu) ((mem_bits x _).2 hv) hadj.ne hadj

theorem nand2_clause : nand2 ∈ clauses2 := ⟨le_rfl, (![1,1] : Fin 2 → ZMod 2), rfl⟩

theorem graphs_count (k : ℕ) : graphs k ⊆ counts clauses2 k := by
  rintro q ⟨G, rfl⟩
  let E : Finset (Fin k × Fin k) := {p | G.Adj p.1 p.2}
  let e : Fin #E → Fin k × Fin k := fun j => (E.equivFin.symm j).1
  refine ⟨edgeFormula e, fun _ => nand2_clause, graph_formula_proof G e fun u v => ?_⟩
  constructor
  · intro h
    have hE : (u, v) ∈ E := by simp [E, h]
    exact ⟨E.equivFin ⟨(u, v), hE⟩, Or.inl (by simp [e])⟩
  · rintro ⟨j, h⟩
    have hj : e j ∈ E := (E.equivFin.symm j).2
    rcases h with h | h
    · rw [h] at hj; exact (mem_filter.1 hj).2
    · rw [h] at hj; exact (mem_filter.1 hj).2.symm

/-- Lemma 11.1, first sentence. -/
theorem as_formulas_proof (k : ℕ) (hk : 1 ≤ k) :
    counts tests k = linearSizes k ∪ {0} ∧
    graphs k ⊆ counts clauses2 k ∧ counts clauses2 k ⊆ counts tests k := by
  refine ⟨Set.Subset.antisymm (fun c hc => count_sizes hc) ?_, graphs_count k,
    counts_mono (fun _ => clause_test) k⟩
  rintro q (hq | hq)
  · exact sizes_count hk hq
  · rw [Set.mem_singleton_iff.1 hq]; exact zero_count hk

/-! ## Densities -/

theorem densities_mono {L L' : Set Relation} (h : L ⊆ L') : densities L ⊆ densities L' := by
  rintro y ⟨k, c, hc, rfl⟩
  exact ⟨k, c, counts_mono h k hc, rfl⟩

/-- The clauses `x` and `¬x` on one variable: no solution. -/
theorem zero_clauses2 : 0 ∈ counts clauses2 1 := by
  rw [← card_empty (α := Fin 1 → ZMod 2)]
  refine counts_of_mem (L := clauses2) (Fintype.card_fin 1)
    (fun a : ZMod 2 => (⟨1, le_rfl, {fun _ => a}ᶜ⟩ : Relation))
    (fun a => ⟨by norm_num, fun _ => a, rfl⟩) (fun _ _ => 0)
    ∅ fun x => ⟨fun h => absurd h (notMem_empty x), fun h => ?_⟩
  exact absurd rfl (h (x 0))

theorem one_section : (1:ℝ) ∈ sectionDensities := by
  have h := count_sizes (full_mem_counts tests 1)
  rcases h with h | h
  · exact Or.inl ⟨1, le_rfl, _, h, by norm_num⟩
  · simp at h

/-- The remarks before Theorem 1.5. -/
theorem language_densities_proof :
    densities tests = sectionDensities ∧
    graphDensities ∪ {0} ⊆ densities clauses2 ∧ densities clauses2 ⊆ sectionDensities := by
  have h : densities tests = sectionDensities := by
    apply Set.Subset.antisymm
    · rintro y ⟨k, c, hc, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h1 := count_le hc
        rw [pow_zero] at h1
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl
        · right; simp
        · rw [show (((1:ℕ):ℝ) / 2^0) = 1 by norm_num]; exact one_section
      · rcases count_sizes hc with h | h
        · exact Or.inl ⟨k, hk, c, h, rfl⟩
        · right; rw [Set.mem_singleton_iff.1 h]; simp
    · rintro y (⟨k, hk, a, ha, rfl⟩ | hy)
      · exact ⟨k, a, sizes_count hk ha, rfl⟩
      · exact ⟨1, 0, zero_count le_rfl, by rw [Set.mem_singleton_iff.1 hy]; simp⟩
  refine ⟨h, ?_, h ▸ densities_mono fun _ => clause_test⟩
  rintro y (⟨k, a, ha, rfl⟩ | hy)
  · exact ⟨k, a, graphs_count k ha, rfl⟩
  · exact ⟨1, 0, zero_clauses2, by rw [Set.mem_singleton_iff.1 hy]; simp⟩

end FiniteMath.Verification.CubeSectionLanguages.Lang
