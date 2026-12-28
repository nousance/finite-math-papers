module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Review.BinaryProductProof.FrontCompleteType

@[expose] public section

/-! # The numbers of cliques of each size determine a threshold graph

The polynomial of the clique numbers is multiplied by `1 + X` if a universal vertex is added,
and `X` is added to it for an isolated vertex. Its value at `-1` is zero just in the first case,
unless the graph is empty. -/

noncomputable section
namespace SignProjection.Front

open Set Module Polynomial
open scoped Classical

/-- The number of cliques of each size inside `S` as a polynomial. -/
def cliquePoly {V : Type} (G : SimpleGraph V) (S : Finset V) : ℤ[X] :=
  ∑ K ∈ cliqueSets G S, X ^ K.card

theorem cliquePoly_empty {V : Type} (G : SimpleGraph V) : cliquePoly G ∅ = 1 := by
  have : cliqueSets G ∅ = {∅} := by
    ext K; rw [mem_cliqueSets, Finset.subset_empty, Finset.mem_singleton]
    exact and_iff_left_of_imp fun h => by rw [h]; simp
  rw [cliquePoly, this]; simp

theorem cliquePoly_vertex {V : Type} [DecidableEq V] (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S) :
    cliquePoly G (insert v S) = cliquePoly G S + X * cliquePoly G (S.filter (G.Adj v)) := by
  have split : cliqueSets G (insert v S) =
      cliqueSets G S ∪ (cliqueSets G (S.filter (G.Adj v))).image (insert v) := by
    ext K
    rw [Finset.mem_union, Finset.mem_image, mem_cliqueSets, mem_cliqueSets]
    constructor
    · rintro ⟨sub, c⟩
      by_cases mem : v ∈ K
      · refine .inr ⟨K.erase v, mem_cliqueSets.2 ⟨fun a ha => ?_, ?_⟩, Finset.insert_erase mem⟩
        · obtain ⟨ne, ha⟩ := Finset.mem_erase.1 ha
          exact Finset.mem_filter.2 ⟨(Finset.mem_insert.1 (sub ha)).resolve_left ne,
            c mem ha (Ne.symm ne)⟩
        · exact c.subset (by exact_mod_cast Finset.erase_subset _ _)
      · exact .inl ⟨fun a ha => (Finset.mem_insert.1 (sub ha)).resolve_left
          fun e => mem (e ▸ ha), c⟩
    · rintro (⟨sub, c⟩ | ⟨L, hL, rfl⟩)
      · exact ⟨sub.trans (Finset.subset_insert _ _), c⟩
      · obtain ⟨sub, c⟩ := mem_cliqueSets.1 hL
        refine ⟨Finset.insert_subset_insert _ (sub.trans (Finset.filter_subset _ _)), ?_⟩
        rw [Finset.coe_insert]
        exact SimpleGraph.isClique_insert.2 ⟨c, fun b hb _ => (Finset.mem_filter.1 (sub hb)).2⟩
  have out : ∀ L ∈ cliqueSets G (S.filter (G.Adj v)), v ∉ L := fun L hL mem =>
    hv (Finset.mem_filter.1 ((mem_cliqueSets.1 hL).1 mem)).1
  rw [cliquePoly, split, Finset.sum_union, Finset.sum_image]
  · congr 1
    rw [cliquePoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L hL => by
      rw [Finset.card_insert_of_notMem (out L hL), pow_succ, mul_comm]
  · intro K hK L hL e
    rw [← Finset.erase_insert (out K hK), ← Finset.erase_insert (out L hL)]
    exact congrArg (fun M => M.erase v) e
  · rw [Finset.disjoint_left]
    intro K hK h
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.1 h
    exact hv ((mem_cliqueSets.1 hK).1 (Finset.mem_insert_self _ _))

/-- The larger of two numbers decides whether they are joined. -/
def numbers (U : Set ℕ) : SimpleGraph ℕ where
  Adj v w := v ≠ w ∧ max v w ∈ U
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def wordPoly (U : Set ℕ) (m : ℕ) : ℤ[X] := cliquePoly (numbers U) (Finset.range m)

theorem wordPoly_zero (U : Set ℕ) : wordPoly U 0 = 1 := cliquePoly_empty _

theorem wordPoly_mem {U : Set ℕ} {m : ℕ} (h : m ∈ U) :
    wordPoly U (m+1) = (1 + X) * wordPoly U m := by
  rw [wordPoly, Finset.range_add_one, cliquePoly_vertex _ Finset.notMem_range_self,
    Finset.filter_true_of_mem fun i hi => ?_, add_mul, one_mul]
  · rfl
  · have := Finset.mem_range.1 hi
    exact ⟨this.ne', by rwa [max_eq_left this.le]⟩

theorem wordPoly_notMem {U : Set ℕ} {m : ℕ} (h : m ∉ U) :
    wordPoly U (m+1) = wordPoly U m + X := by
  rw [wordPoly, Finset.range_add_one, cliquePoly_vertex _ Finset.notMem_range_self,
    Finset.filter_false_of_mem fun i hi => ?_, cliquePoly_empty, mul_one]
  · rfl
  · have := Finset.mem_range.1 hi
    exact fun c => h (by have := c.2; rwa [max_eq_left (Finset.mem_range.1 hi).le] at this)

theorem wordPoly_value (U : Set ℕ) (m : ℕ) : (wordPoly U (m+1)).eval (-1) ≤ 0 := by
  induction m with
  | zero =>
    by_cases h : 0 ∈ U
    · rw [wordPoly_mem h]; simp
    · rw [wordPoly_notMem h, wordPoly_zero]; simp
  | succ m ih =>
    by_cases h : m+1 ∈ U
    · rw [wordPoly_mem h]; simp
    · rw [wordPoly_notMem h]; simp; linarith

theorem word_iff {U : Set ℕ} {m : ℕ} (pos : 0 < m) :
    m ∈ U ↔ (wordPoly U (m+1)).eval (-1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  by_cases h : m+1 ∈ U
  · refine iff_of_true h ?_
    rw [wordPoly_mem h]; simp
  · refine iff_of_false h ?_
    rw [wordPoly_notMem h]
    have := wordPoly_value U m
    simp only [eval_add, eval_X]
    omega

/-- The polynomial determines the word except for the first letter. -/
theorem word_eq {U U' : Set ℕ} {m : ℕ} (h : wordPoly U m = wordPoly U' m) :
    ∀ i, 0 < i → i < m → (i ∈ U ↔ i ∈ U') := by
  induction m with
  | zero => intro i _ hi; omega
  | succ m ih =>
    intro i pos hi
    have last (hm : 0 < m) : m ∈ U ↔ m ∈ U' := by rw [word_iff hm, word_iff hm, h]
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with lt | rfl
    · refine ih ?_ i pos lt
      have ne : (1 + X : ℤ[X]) ≠ 0 := fun e => by
        have := congrArg (eval 0) e; simp at this
      by_cases hU : m ∈ U
      · have hU' := (last (by omega)).1 hU
        rw [wordPoly_mem hU, wordPoly_mem hU'] at h
        exact mul_left_cancel₀ ne h
      · have hU' := fun c => hU ((last (by omega)).2 c)
        rw [wordPoly_notMem hU, wordPoly_notMem hU'] at h
        exact add_right_cancel h
    · exact last pos

variable {V W : Type} [Fintype V] [Fintype W]

/-- A threshold graph from a word. -/
theorem Threshold.word {G : SimpleGraph V} (t : Threshold G) :
    ∃ (e : V ≃ Fin (Fintype.card V)) (U : Set ℕ),
      ∀ v w, G.Adj v w ↔ (numbers U).Adj (e v).val (e w).val := by
  obtain ⟨e, U, h⟩ := t
  refine ⟨e, {n | ∃ i ∈ U, i.val = n}, fun v w => ?_⟩
  have key : ∀ v w, e v < e w → (G.Adj v w ↔
      (numbers {n | ∃ i ∈ U, i.val = n}).Adj (e v).val (e w).val) := by
    intro v w lt
    rw [h v w lt]
    change _ ↔ (e v).val ≠ (e w).val ∧ max (e v).val (e w).val ∈ _
    rw [max_eq_right (Fin.le_def.1 lt.le)]
    refine ⟨fun m => ⟨(Fin.lt_def.1 lt).ne, _, m, rfl⟩, ?_⟩
    rintro ⟨-, i, hi, e'⟩
    rwa [← Fin.ext e']
  rcases lt_trichotomy (e v) (e w) with lt | eq | gt
  · exact key v w lt
  · obtain rfl := e.injective eq
    exact iff_of_false (G.loopless.irrefl _) ((numbers _).loopless.irrefl _)
  · rw [G.adj_comm, (numbers _).adj_comm]
    exact key w v gt

theorem word_cliquePoly {G : SimpleGraph V} {n : ℕ} (e : V ≃ Fin n) {U : Set ℕ}
    (h : ∀ v w, G.Adj v w ↔ (numbers U).Adj (e v).val (e w).val) :
    cliquePoly G Finset.univ = wordPoly U n := by
  let f : V ↪ ℕ := e.toEmbedding.trans Fin.valEmbedding
  have eq : cliqueSets (numbers U) (Finset.range n) =
      (cliqueSets G Finset.univ).map (Finset.mapEmbedding f).toEmbedding := by
    ext K
    rw [Finset.mem_map, mem_cliqueSets]
    constructor
    · rintro ⟨sub, c⟩
      have surj : (Finset.univ.map f) = Finset.range n := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨v, rfl⟩; exact (e v).isLt
        · intro hi; exact ⟨e.symm ⟨i, hi⟩, by simp [f]⟩
      rw [← surj] at sub
      obtain ⟨L, -, rfl⟩ := Finset.subset_map_iff.1 sub
      refine ⟨L, mem_cliqueSets.2 ⟨Finset.subset_univ _, fun v hv w hw ne => ?_⟩, rfl⟩
      rw [h]
      exact c (Finset.mem_coe.2 (Finset.mem_map_of_mem f hv))
        (Finset.mem_coe.2 (Finset.mem_map_of_mem f hw)) (f.injective.ne ne)
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨-, c⟩ := mem_cliqueSets.1 hL
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hi
        exact Finset.mem_range.2 (e v).isLt
      · intro i hi j hj ne
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hi)
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hj)
        exact (h v w).1 (c hv hw fun h => ne (by rw [h]))
  rw [wordPoly, cliquePoly, cliquePoly, eq, Finset.sum_map]
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  exact (Finset.card_map f).symm

/-- The number of cliques with `k` vertices. -/
def cliqueNumber {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {C : Finset V | G.IsClique ↑C ∧ C.card = k}.ncard

theorem cliquePoly_coeff (G : SimpleGraph V) (k : ℕ) :
    (cliquePoly G Finset.univ).coeff k = cliqueNumber G k := by
  rw [cliquePoly, finsetSum_coeff, cliqueNumber, ← count_ncard]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext C
  simp [mem_cliqueSets, eq_comm]

theorem cliqueNumber_one (G : SimpleGraph V) : cliqueNumber G 1 = Fintype.card V := by
  have : {C : Finset V | G.IsClique ↑C ∧ C.card = 1} = range fun v : V => ({v} : Finset V) := by
    ext C
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      simp
  rw [cliqueNumber, this, ← image_univ, ncard_image_of_injective _ Finset.singleton_injective,
    ncard_univ, Nat.card_eq_fintype_card]

theorem Threshold.determined {G : SimpleGraph V} {H : SimpleGraph W} (hG : Threshold G)
    (hH : Threshold H) (same : ∀ k, cliqueNumber G k = cliqueNumber H k) :
    Nonempty (G ≃g H) := by
  have card : Fintype.card V = Fintype.card W := by
    rw [← cliqueNumber_one G, ← cliqueNumber_one H, same]
  obtain ⟨e, U, hU⟩ := hG.word
  obtain ⟨f, U', hU'⟩ := hH.word
  have eq : wordPoly U (Fintype.card V) = wordPoly U' (Fintype.card V) := by
    rw [← word_cliquePoly e hU]
    conv_rhs => rw [card]
    rw [← word_cliquePoly f hU']
    ext k
    rw [cliquePoly_coeff, cliquePoly_coeff, same]
  have letters := word_eq eq
  let g : V ≃ W := (e.trans (finCongr card)).trans f.symm
  refine ⟨⟨g, fun {v w} => ?_⟩⟩
  rw [hU', hU]
  have val (v : V) : (f (g v)).val = (e v).val := by simp [g]
  rw [val, val]
  refine and_congr_right fun ne => (letters _ ?_ (max_lt (e v).isLt (e w).isLt)).symm
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact lt_max_of_lt_right (by omega)
  · exact lt_max_of_lt_left (by omega)

end SignProjection.Front
