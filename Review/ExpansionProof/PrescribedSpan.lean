module

public import Review.ExpansionProof.PrescribedDefs
public import Review.ExpansionProof.SpanSelection
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-!
# Retaining spanning columns including the prescribed columns

A spanning choice preserves all left relations. Right relations extend by
zero on omitted columns, with exactly the same projected support. Both
properties hold for each realization of the sample.
-/

noncomputable section
namespace FiniteMath.Boundary.Prescribed

open Finset Module
open scoped Classical Matrix

variable {m l p q k s t : ℕ} {ι : Type}

theorem longLeft.independent {A : Matrix (Fin p ⊕ Fin m) ι ℝ}
    (h : longLeft s A) : LinearIndependent ℝ (A.row ∘ Sum.inl) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let u : Fin p ⊕ Fin m → ℝ := Sum.elim g 0
  have hu : u ᵥ* A = 0 := by
    rw [Matrix.vecMul_eq_sum, Fintype.sum_sum_type]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, sum_const_zero, add_zero]
    exact hg
  by_contra hi
  have hne : u ≠ 0 := fun e => hi (congrFun e (.inl i))
  have hsup := h u hu hne
  simp [twoSupport, u] at hsup

theorem exists_relation {A : Matrix (Fin p ⊕ Fin m) ι ℝ} [Finite ι]
    (hr : A.rank ≤ t) (ht : t < p + m) :
    ∃ u, u ᵥ* A = 0 ∧ u ≠ 0 := by
  have hn : ¬ Function.Injective (fun u => u ᵥ* A) := by
    intro h
    have he := (Matrix.vecMul_injective_iff.mp h).rank_matrix
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at he
    omega
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hn
  exact ⟨u-v, by rw [Matrix.sub_vecMul, huv, sub_self], sub_ne_zero.mpr hne⟩

/-- The prescribed columns are always retained, followed by the selected
random columns in the order specified by r. -/
def cols (A : Matrix ι (Fin q ⊕ Fin l) ℝ) (r : Fin k → Fin l) :=
  A.submatrix id (Sum.map id r)

def spans (A : Matrix ι (Fin q ⊕ Fin l) ℝ) (r : Fin k → Fin l) : Prop :=
  ∀ j, A.col j ∈ Submodule.span ℝ (Set.range (A.col ∘ Sum.map id r))

variable {A : Matrix ι (Fin q ⊕ Fin l) ℝ} {r : Fin k → Fin l}

/-- Extend the independent prescribed columns to a basis chosen among
the columns, then pad the selected random labels up to k. -/
theorem exists_spanning [Finite ι] (hfixed : LinearIndependent ℝ (A.col ∘ Sum.inl))
    (hr : A.rank ≤ q+k) (hk : k ≤ l) :
    ∃ J : Finset (Fin l), ∃ hJ : J.card = k, spans A (J.orderEmbOfFin hJ) := by
  have hstart := (linearIndepOn_range_iff Sum.inl_injective A.col).mpr hfixed
  obtain ⟨B, _, hsub, hspan, hli⟩ :=
    exists_linearIndepOn_extension hstart (Set.subset_univ _)
  have hcard : Fintype.card B ≤ A.rank := by
    change LinearIndependent ℝ (A.col ∘ (Subtype.val : B → _)) at hli
    rw [← finrank_span_eq_card hli, ← Matrix.finrank_span_range_col]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
  let S := (univ : Finset (Fin l)).filter fun j => Sum.inr j ∈ B
  let f := Sum.map (id : Fin q → Fin q) (Subtype.val : ↥S → Fin l)
  have hf : Function.Injective f := Function.injective_id.sumMap Subtype.val_injective
  have hfB : ∀ i, f i ∈ B := by
    rintro (i | i)
    · exact hsub (Set.mem_range_self i)
    · exact (mem_filter.mp i.property).2
  have hS : S.card ≤ k := by
    have h := Fintype.card_le_of_injective (fun i => (⟨f i, hfB i⟩ : B))
      (fun _ _ h => hf (congrArg Subtype.val h))
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    exact Nat.le_of_add_le_add_left (h.trans (hcard.trans hr))
  obtain ⟨J, hSJ, hJ⟩ := exists_superset_card_eq hS (by simpa using hk)
  refine ⟨J, hJ, fun j => ?_⟩
  have hj : A.col j ∈ Submodule.span ℝ (A.col '' B) :=
    hspan ⟨j, Set.mem_univ _, rfl⟩
  refine Submodule.span_mono ?_ hj
  rintro _ ⟨i | i, hi, rfl⟩
  · exact ⟨Sum.inl i, rfl⟩
  · have hiJ : i ∈ Set.range (J.orderEmbOfFin hJ) := by
      rw [range_orderEmbOfFin]
      exact hSJ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    obtain ⟨z, rfl⟩ := hiJ
    exact ⟨Sum.inr z, rfl⟩

/-- Every left relation of a spanning restriction is a left relation on
the original matrix with exactly the same coefficients. -/
theorem spans.persist [Fintype ι] (h : spans A r) {u : ι → ℝ}
    (hu : u ᵥ* cols A r = 0) : u ᵥ* A = 0 := by
  have hzero (y : ι → ℝ)
      (hy : y ∈ Submodule.span ℝ (Set.range (A.col ∘ Sum.map id r))) :
      ∑ i, u i * y i = 0 := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact congrFun hu i
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply, mul_add, sum_add_distrib, ha, hb, add_zero]
    | smul a b _ hb =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← mul_sum, hb, mul_zero]
  exact funext fun j => hzero _ (h j)

/-- A right relation on selected columns extends by zero outside those
columns. The prescribed coordinates are unchanged. -/
theorem longRight_cols (hr : Function.Injective r) (h : longLeft s Aᵀ) :
    longLeft s (cols A r)ᵀ := by
  intro u hu hne
  let f := Sum.map (id : Fin q → Fin q) r
  have hf : Function.Injective f := Function.injective_id.sumMap hr
  let v := Sum.elim (u ∘ Sum.inl) (padRows r (u ∘ Sum.inr))
  have hv (i) : v (f i) = u i := by
    cases i with
    | inl i => rfl
    | inr i => exact padRows_apply hr _ i
  have hv₀ : v ≠ 0 := by
    intro he
    exact hne (funext fun i => (hv i).symm.trans (congrFun he (f i)))
  have hrel : v ᵥ* Aᵀ = 0 := by
    funext j
    change ∑ i, v i * A j i = 0
    rw [← sum_subset (subset_univ (univ.image f)) ?_, sum_image hf.injOn]
    · simp_rw [hv]
      exact congrFun hu j
    · rintro (i | i) _ hi
      · exact (hi (mem_image.mpr ⟨Sum.inl i, mem_univ _, rfl⟩)).elim
      · have hn : ¬∃ a, r a = i := by
          rintro ⟨a, rfl⟩
          exact hi (mem_image.mpr ⟨Sum.inr a, mem_univ _, rfl⟩)
        change padRows r (u ∘ Sum.inr) i * _ = 0
        rw [padRows, Function.extend_apply' _ _ _ hn, Pi.zero_apply, zero_mul]
  have hs := h v hrel hv₀
  change s < twoSupport (padRows r (u ∘ Sum.inr)) at hs
  rwa [twoSupport_padRows hr] at hs

theorem array_cols (C : Block p q) (F : Block p l) (G : Block m q)
    (x : Sample m l) (r : Fin k → Fin l) :
    cols (array C F G x) r = array C (F.submatrix id r) G (subSample id r x) := by
  simpa only [Sum.map_id_id, Matrix.submatrix_id_id] using!
    Matrix.fromBlocks_submatrix_sumMap C F G (realMat x) id id id r

theorem array_transpose (C : Block p q) (F : Block p l) (G : Block m q) (x : Sample m l) :
    (array C F G x)ᵀ = array Cᵀ Gᵀ Fᵀ (transpose x) :=
  Matrix.fromBlocks_transpose _ _ _ _

theorem event_transpose {C : Block p q} {F : Block p l} {G : Block m q} {x : Sample m l}
    (hx : event t s C F G x) :
    event t s Cᵀ Gᵀ Fᵀ (transpose x) := by
  unfold event
  rw [← array_transpose]
  exact ⟨by rw [Matrix.rank_transpose]; exact hx.1, hx.2.2, hx.2.1⟩

theorem event_cols {C : Block p q} {F : Block p l} {G : Block m q} {x : Sample m l}
    (hx : event t s C F G x) (hr : Function.Injective r) (hspan : spans (array C F G x) r) :
    event t s C (F.submatrix id r) G (subSample id r x) := by
  unfold event
  rw [← array_cols]
  refine ⟨((array C F G x).rank_submatrix_le id (Sum.map id r)).trans hx.1,
    fun u hu => hx.2.1 u (hspan.persist hu), longRight_cols hr hx.2.2⟩

end FiniteMath.Boundary.Prescribed
end
