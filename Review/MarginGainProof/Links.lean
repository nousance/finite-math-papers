module

public import Review.MarginGainProof.Affine
public import Review.MarginGainProof.Local
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

/-! # Local relations and links -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module
open scoped Classical

/-- A subspace of dimension at least k has k vectors dual to k coordinates. -/
lemma dual_family {ι : Type*} [Fintype ι] (k : ℕ) (S : Submodule ℚ (ι → ℚ)) (hS : k ≤ finrank ℚ S) :
    ∃ (P : Fin k ↪ ι) (l : Fin k → ι → ℚ), (∀ b, l b ∈ S) ∧ ∀ b b', l b (P b') = if b = b' then 1 else 0 := by
  let e := Fintype.equivFin ι
  let L : Fin (Fintype.card ι) → Dual ℚ S := fun i => (LinearMap.proj (e.symm i)).comp S.subtype
  have sep0 : ∀ x : S, (∀ i ∈ (Set.univ : Set (Fin (Fintype.card ι))), L i x = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext; funext i
    have := hx (e i) (Set.mem_univ _)
    simpa [L] using this
  obtain ⟨b, -, -, -, cb, sep⟩ := extend_pivots L (linearIndepOn_empty ℚ _) (Set.empty_subset Set.univ) sep0
  obtain ⟨b', hb', cb'⟩ := exists_subset_card_eq (s := b) (n := k) (by omega)
  let f : Fin k ≃ b' := (b'.equivFinOfCardEq cb').symm
  let P : Fin k ↪ ι := ⟨fun i => e.symm (f i), fun i i' h => f.injective (Subtype.ext (e.symm.injective h))⟩
  choose l hl using fun i : Fin k => prescribe L b cb sep fun j => if j = f i then 1 else 0
  refine ⟨P, fun i => l i, fun i => (l i).2, fun i i' => ?_⟩
  have := hl i (f i') (hb' (f i').2)
  refine Eq.trans this ?_
  by_cases h : i = i'
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (f.injective (Subtype.ext h')).symm]

/-- A few columns have the same relations as all columns. -/
lemma few_columns {ι : Type} [Fintype ι] {n : ℕ} (hn : 0 < n) (A : ι → Fin n → Bool) :
    ∃ g : Fin (Fintype.card ι + 1) → Fin n, ∀ l : ι → ℚ, ∀ q, (∀ j, ∑ i, (if A i (g j) then l i else 0) = q) →
      ∀ j, ∑ i, (if A i j then l i else 0) = q := by
  let col : Fin n → Option ι → ℚ := fun j o => o.elim 1 fun i => if A i j then 1 else 0
  obtain ⟨f, fs, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range col)
  choose h hh using fs
  have rk : finrank ℚ (Submodule.span ℚ (Set.range col)) ≤ Fintype.card ι + 1 := by
    have := Submodule.finrank_le (Submodule.span ℚ (Set.range col))
    rwa [Module.finrank_pi, Fintype.card_option] at this
  obtain ⟨g, hg⟩ : ∃ g : Fin (Fintype.card ι + 1) → Fin n, ∀ i : Fin (finrank ℚ (Submodule.span ℚ (Set.range col))),
      g ⟨i, by omega⟩ = h i :=
    ⟨fun i => if hi : (i : ℕ) < finrank ℚ (Submodule.span ℚ (Set.range col)) then h ⟨i, hi⟩ else ⟨0, hn⟩, fun i => dif_pos i.2⟩
  refine ⟨g, fun l q H j => ?_⟩
  let φ : (Option ι → ℚ) →ₗ[ℚ] ℚ := ∑ i, l i • LinearMap.proj (some i) - q • LinearMap.proj none
  have φc : ∀ j, φ (col j) = ∑ i, (if A i j then l i else 0) - q := by
    intro j
    simp only [φ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, col, Option.elim, smul_eq_mul, mul_one]
    congr 1
    apply sum_congr rfl; intro i _; split_ifs <;> simp
  have van : Submodule.span ℚ (Set.range f) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := H ⟨i, by omega⟩
    rw [hg] at this
    show φ (f i) = 0
    rw [← hh, φc]
    exact sub_eq_zero.2 this
  have mem : col j ∈ Submodule.span ℚ (Set.range f) := by rw [sp]; exact Submodule.subset_span ⟨j, rfl⟩
  have : φ (col j) = 0 := van mem
  rw [φc] at this
  exact sub_eq_zero.1 this

/-- Two rows are linked if they are equal or, at density one half, complementary. -/
def Linked {m n : ℕ} (p : ℝ) (X : Table m n) (i i' : Fin m) : Prop :=
  X i = X i' ∨ p = 1 / 2 ∧ ∀ j, X i j = !X i' j

/-- A forest with k edges, all of them links. -/
def Forest {m n : ℕ} (p : ℝ) (k : ℕ) (X : Table m n) : Prop :=
  ∃ G : SimpleGraph (Fin m), G.IsAcyclic ∧ G.edgeSet.ncard = k ∧ ∀ i i', G.Adj i i' → Linked p X i i'

/-- Pivot rows, each linked to a row that is no pivot, form a forest. -/
lemma star_forest {m n k : ℕ} (p : ℝ) (X : Table m n) (P : Fin k ↪ Fin m) (g : Fin k → Fin m) (hg : ∀ b b', g b ≠ P b')
    (h : ∀ b, Linked p X (P b) (g b)) : Forest p k X := by
  have symm : ∀ i i', Linked p X i i' → Linked p X i' i := by
    rintro i i' (h | ⟨h, h'⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, fun j => by rw [h' j, Bool.not_not]⟩
  let G : SimpleGraph (Fin m) := SimpleGraph.fromEdgeSet (Set.range fun b => s(P b, g b))
  have adj : ∀ i i', G.Adj i i' ↔ ∃ b, (P b = i ∧ g b = i') ∨ (P b = i' ∧ g b = i) := by
    intro i i'
    simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_range, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨b, h⟩, -⟩; exact ⟨b, h⟩
    · rintro ⟨b, h⟩
      refine ⟨⟨b, h⟩, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hg b b).symm
      · exact hg b b
  refine ⟨G, ?_, ?_, ?_⟩
  · -- a pivot has one neighbour
    have key : ∀ b, G.IsBridge s(P b, g b) := by
      intro b
      rw [SimpleGraph.isBridge_iff]
      rintro ⟨w⟩
      have gen : ∀ {x y : Fin m} (_ : (G.deleteEdges {s(P b, g b)}).Walk x y), x = P b → y = g b → False := by
        intro x y w ex ey
        cases w with
        | nil => exact hg b b (ey.symm.trans ex)
        | cons h' w =>
          rw [SimpleGraph.deleteEdges_adj] at h'
          obtain ⟨h1, h2⟩ := h'
          subst ex
          obtain ⟨b', h3 | h3⟩ := (adj _ _).1 h1
          · obtain rfl := P.injective h3.1
            apply h2; rw [← h3.2]; rfl
          · exact hg b' b h3.2
      exact gen w rfl rfl
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro i i' h'
    obtain ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (adj _ _).1 h'
    · exact key b
    · rw [Sym2.eq_swap]; exact key b
  · have e : G.edgeSet = Set.range fun b => s(P b, g b) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
      rintro _ ⟨b, rfl⟩ hd
      exact hg b b (Sym2.mk_isDiag_iff.1 hd).symm
    rw [e, Set.ncard_range_of_injective]
    · simp
    · intro b b' e
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact P.injective h1
      · exact absurd h1.symm (hg b' b)
  · intro i i' h'
    obtain ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (adj _ _).1 h'
    · exact h b
    · exact symm _ _ (h b)

/-- A relation with one free input is a link. -/
lemma link_of_one {ι : Type} [Fintype ι] {n a k : ℕ} {p : ℝ} (ha : (a : ℝ) = p * n) (a0 : 0 < a) (an : a < n)
    (A : ι → Fin n → Bool) (r : ∀ i, ∑ j, (A i j).toNat = a) (P : Fin k ↪ ι) (l : Fin k → ι → ℚ)
    (hl : ∀ b b', l b (P b') = if b = b' then 1 else 0) (q : Fin k → ℚ) (hq : ∀ b j, ∑ i, (if A i j then l b i else 0) = q b)
    (b : Fin k) (one : ∀ i i', (∀ b', i ≠ P b') → (∀ b', i' ≠ P b') → l b i ≠ 0 → l b i' ≠ 0 → i = i') :
    ∃ i, (∀ b', i ≠ P b') ∧ (A (P b) = A i ∨ p = 1 / 2 ∧ ∀ j, A (P b) j = !A i j) := by
  -- both values occur in every row
  have both : ∀ i, ∀ x : Bool, ∃ j, A i j = x := by
    intro i x
    by_contra h
    push Not at h
    cases x
    · have : ∑ j, (A i j).toNat = n := by
        rw [sum_congr rfl fun j _ => show (A i j).toNat = 1 by have := h j; simp at this; simp [this]]; simp
      have := r i; omega
    · have : ∑ j, (A i j).toNat = 0 := sum_eq_zero fun j _ => by have := h j; simp at this; simp [this]
      have := r i; omega
  have val : ∀ i, (∀ i', (∀ b', i' ≠ P b') → l b i' ≠ 0 → i' = i) → (∀ b', i ≠ P b') → ∀ j,
      (if A (P b) j then (1 : ℚ) else 0) + (if A i j then l b i else 0) = q b := by
    intro i hi iP j
    rw [← hq b j, ← sum_subset (subset_univ ({P b, i} : Finset ι)), sum_pair (iP b).symm, hl, ite_eq_left rfl]
    rintro i' - hi'
    simp only [mem_insert, mem_singleton, not_or] at hi'
    by_cases h : ∀ b', i' ≠ P b'
    · have : l b i' = 0 := by by_contra h0; exact hi'.2 (hi i' h h0)
      rw [this, ite_self]
    · push Not at h
      obtain ⟨b', rfl⟩ := h
      have : l b (P b') = 0 := by rw [hl]; exact ite_eq_right (by rintro rfl; exact hi'.1 rfl)
      rw [this, ite_self]
  by_cases ex : ∃ i, (∀ b', i ≠ P b') ∧ l b i ≠ 0
  · obtain ⟨i, iP, li⟩ := ex
    have v := val i (fun i' h h' => one i' i h iP h' li) iP
    refine ⟨i, iP, ?_⟩
    obtain ⟨j0, h0⟩ := both i false
    obtain ⟨j1, h1⟩ := both i true
    have v0 := v j0
    have v1 := v j1
    rw [h0] at v0; rw [h1] at v1
    simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at v0 v1
    cases x0 : A (P b) j0 <;> cases x1 : A (P b) j1 <;> rw [x0] at v0 <;> rw [x1] at v1 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at v0 v1
    · exact absurd (by linarith) li
    · left; funext j
      have vj := v j
      have m1 : l b i = -1 := by linarith
      rw [m1, ← v0] at vj
      cases y0 : A (P b) j <;> cases y1 : A i j <;> simp [y0, y1] at vj ⊢
    · right
      have m1 : l b i = 1 := by linarith
      have comp : ∀ j, A (P b) j = !A i j := by
        intro j
        have vj := v j
        rw [m1, ← v0] at vj
        cases y0 : A (P b) j <;> cases y1 : A i j <;> simp [y0, y1] at vj ⊢
      refine ⟨?_, comp⟩
      have s1 := r (P b)
      have s2 := r i
      have s3 : ∑ j, (A (P b) j).toNat + ∑ j, (A i j).toNat = n := by
        rw [← sum_add_distrib, sum_congr rfl fun j _ => show (A (P b) j).toNat + (A i j).toNat = 1 by rw [comp j]; cases A i j <;> rfl]; simp
      have s4 : (a : ℝ) + a = n := by exact_mod_cast (by omega : a + a = n)
      have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have : (p - 1 / 2) * n = 0 := by rw [ha] at s4; linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h n0.ne'
    · exact absurd (by linarith) li
  · exfalso
    push Not at ex
    have v : ∀ j, (if A (P b) j then (1 : ℚ) else 0) = q b := by
      intro j
      rw [← hq b j, ← sum_subset (subset_univ ({P b} : Finset ι)), sum_singleton, hl, ite_eq_left rfl]
      rintro i' - hi'
      rw [mem_singleton] at hi'
      by_cases h : ∀ b', i' ≠ P b'
      · rw [ex i' h, ite_self]
      · push Not at h
        obtain ⟨b', rfl⟩ := h
        have : l b (P b') = 0 := by rw [hl]; exact ite_eq_right (by rintro rfl; exact hi' rfl)
        rw [this, ite_self]
    obtain ⟨j0, h0⟩ := both (P b) false
    obtain ⟨j1, h1⟩ := both (P b) true
    have := (v j0).trans (v j1).symm
    rw [h0, h1] at this; simp at this

end MarginGain
