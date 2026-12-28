module

public import Review.MarginHalfProof.Halves
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Complementary pairs of rows -/

noncomputable section
namespace MarginHalf
open Finset
open scoped Classical

variable {n : ℕ}

/-- The real vector of a binary row. -/
def vec (x : Fin n → Bool) : Fin n → ℝ := fun j => if x j then 1 else 0

/-- The real matrix of a table. -/
def mat {m : ℕ} (X : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if X i j then (1 : ℝ) else 0

lemma rank_span {m d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n → ℝ)) (hS : #S ≤ d)
    (h : ∀ i, A i ∈ Submodule.span ℝ (S : Set (Fin n → ℝ))) : A.rank ≤ d := by
  rw [← Matrix.finrank_span_range_row]
  have : Submodule.span ℝ (Set.range A.row) ≤ Submodule.span ℝ (S : Set (Fin n → ℝ)) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h i
  exact (Submodule.finrank_mono this).trans ((finrank_span_finset_le_card S).trans hS)

lemma one_mem {u h : ℕ} (hh : 0 < h) (Y : Fin u → Fin n → Bool) (hY : cols Y = fun _ => h) :
    (fun _ => 1 : Fin n → ℝ) ∈ Submodule.span ℝ (Set.range fun i => vec (Y i)) := by
  have e : (fun _ => 1 : Fin n → ℝ) = (h : ℝ)⁻¹ • ∑ i, vec (Y i) := by
    funext j
    have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    have : ∑ i, vec (Y i) j = h := by
      have := congrFun hY j
      rw [← this]
      unfold cols vec
      push_cast
      apply sum_congr rfl; intro i _; cases Y i j <;> simp
    rw [Pi.smul_apply, Finset.sum_apply, this, smul_eq_mul, inv_mul_cancel₀ h0]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)

lemma vec_flip {u : ℕ} (Y : Fin u → Fin n → Bool) (i : Fin u) : vec (flip Y i) = (fun _ => 1) - vec (Y i) := by
  funext j; simp only [vec, flip, Pi.sub_apply]; by_cases hy : Y i j = true <;> simp [hy]

lemma cols_append {p q : ℕ} (A : Fin p → Fin n → Bool) (B : Fin q → Fin n → Bool) :
    cols (Fin.append A B) = cols A + cols B := by
  funext j; simp only [cols, Pi.add_apply]; rw [Fin.sum_univ_add]; simp

/-- Free first rows of the pairs, then the first row of the original table. -/
def firsts {u t j : ℕ} (hu : 0 < u) (Y : Fin u → Fin n → Bool) (r : Fin j → Fin n → Bool) : Fin t → Fin n → Bool :=
  fun i => if hi : i.1 < j then r ⟨i, hi⟩ else Y ⟨0, hu⟩

/-- The table with t pairs put before Y. -/
def glue {u j : ℕ} (t : ℕ) (hu : 0 < u) (Y : Fin u → Fin n → Bool) (r : Fin j → Fin n → Bool) :
    Fin (t + t + u) → Fin n → Bool :=
  Fin.append (Fin.append (firsts (t := t) hu Y r) (flip (firsts (t := t) hu Y r))) Y

lemma glue_sums {h t j a : ℕ} (hh : 0 < h + h) {Y : Fin (h + h) → Fin (a + a) → Bool} {r : Fin j → Fin (a + a) → Bool}
    (hY : Y ∈ Sums (h + h) a fun _ => h) (hr : r ∈ Tab j (a + a) a) :
    glue t hh Y r ∈ Sums (t + t + (h + h)) a fun _ => t + h := by
  obtain ⟨h1, h2⟩ := mem_sums.1 hY
  have f1 : firsts (t := t) hh Y r ∈ Tab t (a + a) a := by
    rw [mem_tab]; intro i; unfold firsts; split_ifs
    · exact mem_tab.1 hr _
    · exact h1 _
  have f2 := mem_tab.1 (flip_tab f1)
  have f1 := mem_tab.1 f1
  refine mem_sums.2 ⟨fun i => ?_, ?_⟩
  · unfold glue
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa only [Fin.append_left] using f1 i
      · simpa only [Fin.append_right] using f2 i
    · simpa only [Fin.append_right] using h1 i
  · unfold glue
    rw [cols_append, cols_append, h2]
    funext j
    have := flip_cols (firsts (t := t) hh Y r) j
    simp only [Pi.add_apply]; omega

lemma glue_rank {h t j a : ℕ} (hh : 0 < h) {Y : Fin (h + h) → Fin (a + a) → Bool} {r : Fin j → Fin (a + a) → Bool}
    (hY : Y ∈ Sums (h + h) a fun _ => h) : (mat (glue t (by omega) Y r)).rank ≤ h + h + j := by
  let S : Finset (Fin (a + a) → ℝ) := univ.image (fun i => vec (Y i)) ∪ univ.image fun i => vec (r i)
  have cS : #S ≤ h + h + j := by
    refine (card_union_le _ _).trans (add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)) <;> simp
  have y : ∀ i, vec (Y i) ∈ Submodule.span ℝ (S : Set (Fin (a + a) → ℝ)) := fun i =>
    Submodule.subset_span (mem_coe.2 (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  have rr : ∀ i, vec (r i) ∈ Submodule.span ℝ (S : Set (Fin (a + a) → ℝ)) := fun i =>
    Submodule.subset_span (mem_coe.2 (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
  have one : (fun _ => 1 : Fin (a + a) → ℝ) ∈ Submodule.span ℝ (S : Set (Fin (a + a) → ℝ)) := by
    have := one_mem hh Y (mem_sums.1 hY).2
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨i, rfl⟩; exact y i
  have f : ∀ i, vec (firsts (t := t) (by omega : 0 < h + h) Y r i) ∈ Submodule.span ℝ (S : Set (Fin (a + a) → ℝ)) := by
    intro i; unfold firsts; split_ifs
    · exact rr _
    · exact y _
  refine rank_span _ S cS fun i => ?_
  change vec (glue t (by omega) Y r i) ∈ _
  unfold glue
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact f i
    · rw [Fin.append_right, vec_flip]; exact Submodule.sub_mem _ one (f i)
  · rw [Fin.append_right]; exact y i

lemma glue_inj {u t j : ℕ} (hu : 0 < u) (jt : j ≤ t) {Y Y' : Fin u → Fin n → Bool} {r r' : Fin j → Fin n → Bool}
    (e : glue t hu Y r = glue t hu Y' r') : Y = Y' ∧ r = r' := by
  constructor
  · funext i
    have := congrFun e (Fin.natAdd _ i)
    simpa only [glue, Fin.append_right] using this
  · funext i
    have := congrFun e (Fin.castAdd _ (Fin.castAdd _ ⟨i, i.2.trans_le jt⟩))
    simpa only [glue, Fin.append_left, firsts, i.2, dite_true] using this

/-- The number of tables built from complementary pairs. -/
theorem pairs_count {h t j a : ℕ} (hh : 0 < h) (jt : j ≤ t) :
    #(Sums (h + h) a fun _ : Fin (a + a) => h) * (a + a).choose a ^ j ≤
      #{X ∈ Sums (t + t + (h + h)) a (fun _ : Fin (a + a) => t + h) | (mat X).rank ≤ h + h + j} := by
  rw [← card_tab, ← card_product]
  apply card_le_card_of_injOn (fun z => glue t (by omega) z.1 z.2)
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hz)
    exact mem_coe.2 (mem_filter.2 ⟨glue_sums (by omega) h1 h2, glue_rank hh h1⟩)
  · intro z _ w _ e
    exact Prod.ext (glue_inj (by omega) jt e).1 (glue_inj (by omega) jt e).2

end MarginHalf
