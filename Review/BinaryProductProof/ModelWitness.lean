module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-!
# Direct witnesses for the binary product

Represent a binary vector by its support. On the first block the row
supports form a cube and the column supports use at most one coordinate.
On the complementary block we add one row per coordinate and allow
arbitrary column bits. A row support meets any column support in at
most one position. Both families contain all the coordinate vectors.
-/

noncomputable section
namespace SignProjection.Model

open Finset

variable {d : ℕ}

private def bits (u : Finset (Fin d)) (i : Fin d) : ℝ := if i ∈ u then 1 else 0

private theorem bits_injective : Function.Injective (bits (d := d)) := by
  intro u v h
  ext i
  have e := congrFun h i
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> simp [bits, hu, hv] at e ⊢

private theorem bits_dot (u v : Finset (Fin d)) : bits u ⬝ᵥ bits v = (u ∩ v).card := by
  have he (i : Fin d) : bits u i * bits v i = if i ∈ u ∩ v then 1 else 0 := by
    by_cases h : i ∈ u <;> simp [bits, h]
  simp only [dotProduct, he, sum_boole, filter_mem_eq_inter, univ_inter]

private theorem bits_span (A : Finset (Finset (Fin d))) (h : ∀ i : Fin d, {i} ∈ A) :
    Submodule.span ℝ (bits '' (A : Set (Finset (Fin d)))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin d)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨{i}, h i, ?_⟩
  ext j
  simp [bits, Pi.basisFun_apply, Pi.single_apply]

private def rows (s : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  s.powerset ∪ sᶜ.image singleton

private def choices (s : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  insert ∅ (s.image singleton)

private def columns (s : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  (choices s ×ˢ sᶜ.powerset).image fun p => p.1 ∪ p.2

private theorem row_units (s : Finset (Fin d)) (i : Fin d) : {i} ∈ rows s := by
  by_cases hi : i ∈ s
  · exact mem_union_left _ (mem_powerset.mpr (singleton_subset_iff.mpr hi))
  exact mem_union_right _ (mem_image_of_mem singleton (mem_compl.mpr hi))

private theorem column_units (s : Finset (Fin d)) (i : Fin d) : {i} ∈ columns s := by
  by_cases hi : i ∈ s
  · refine mem_image.mpr ⟨({i}, ∅), mem_product.mpr ⟨?_, by simp⟩, by simp⟩
    exact mem_insert_of_mem (mem_image_of_mem singleton hi)
  refine mem_image.mpr ⟨(∅, {i}), mem_product.mpr ⟨mem_insert_self .., ?_⟩, by simp⟩
  exact mem_powerset.mpr (singleton_subset_iff.mpr (mem_compl.mpr hi))

private theorem choice_bound {s u : Finset (Fin d)} (hu : u ∈ choices s) :
    u ⊆ s ∧ u.card ≤ 1 := by
  rcases mem_insert.mp hu with rfl|h
  · simp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  exact ⟨singleton_subset_iff.mpr hi, by simp⟩

/-- The two parts of each column are recovered by restriction. -/
private theorem recover {s : Finset (Fin d)} {p : Finset (Fin d) × Finset (Fin d)}
    (hp : p ∈ choices s ×ˢ sᶜ.powerset) :
    (s ∩ (p.1 ∪ p.2), sᶜ ∩ (p.1 ∪ p.2)) = p := by
  obtain ⟨hu, hv⟩ := mem_product.mp hp
  have h₁ := (choice_bound hu).1
  have h₂ := mem_powerset.mp hv
  have h₃ := disjoint_iff_inter_eq_empty.mp (subset_compl_iff_disjoint_left.mp h₂)
  have h₄ : sᶜ ∩ p.1 = ∅ := disjoint_iff_inter_eq_empty.mp
    (subset_compl_iff_disjoint_left.mp (by rwa [compl_compl]))
  rw [inter_union_distrib_left, inter_union_distrib_left, inter_eq_right.mpr h₁,
    inter_eq_right.mpr h₂, h₃, h₄, union_empty, empty_union]

private theorem cross_bound {s u v : Finset (Fin d)} (hu : u ∈ rows s)
    (hv : v ∈ columns s) : (u ∩ v).card ≤ 1 := by
  rcases mem_union.mp hu with h|h
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    have he : s ∩ (p.1 ∪ p.2) = p.1 := congrArg Prod.fst (recover hp)
    refine (card_le_card (inter_subset_inter (mem_powerset.mp h) (Subset.refl _))).trans ?_
    rw [he]
    exact (choice_bound (mem_product.mp hp).1).2
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact (card_le_card inter_subset_left).trans (by simp)

private theorem rows_card (s : Finset (Fin d)) :
    (rows s).card = 2^s.card + sᶜ.card := by
  have hd : Disjoint s.powerset (sᶜ.image singleton) := by
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_compl.mp hi (singleton_subset_iff.mp (mem_powerset.mp hu))
  rw [rows, card_union_of_disjoint hd, card_powerset,
    card_image_of_injective _ singleton_injective]

private theorem columns_card (s : Finset (Fin d)) :
    (columns s).card = (s.card+1)*2^sᶜ.card := by
  have hc : (choices s).card = s.card + 1 := by
    rw [choices, card_insert_of_notMem, card_image_of_injective _ singleton_injective]
    simp
  rw [columns, card_image_iff.mpr, card_product, hc, card_powerset]
  intro p hp q hq he
  exact (recover hp).symm.trans ((congrArg (fun t => (s ∩ t, sᶜ ∩ t)) he).trans (recover hq))

/-- Spanning binary families giving the product (2^(d-k)+k) 2^k (d-k+1). -/
theorem binary_witness (d k : ℕ) (hk : k ≤ d) :
    ∃ A B : Set (Fin d → ℝ), Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧
      (∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1) ∧
      A.ncard = 2^(d-k)+k ∧ B.ncard = (d-k+1)*2^k := by
  let e := Fin.castLEEmb (Nat.sub_le d k)
  let s := univ.image e
  have hs : s.card = d-k := by
    rw [show s = _ from rfl, card_image_of_injective _ e.injective, card_fin]
  have ht : sᶜ.card = k := by rw [card_compl, Fintype.card_fin, hs, Nat.sub_sub_self hk]
  refine ⟨_, _, bits_span (rows s) (row_units s),
    bits_span (columns s) (column_units s), ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [bits_dot]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (cross_bound hu hv) with h|h <;> simp [h]
  · rw [Set.ncard_image_of_injective _ bits_injective, Set.ncard_coe_finset, rows_card, hs, ht]
  · rw [Set.ncard_image_of_injective _ bits_injective, Set.ncard_coe_finset, columns_card, hs, ht]

end SignProjection.Model
end
