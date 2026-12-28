module

public import Review.WalkExtraProof.BlockMax

@[expose] public section

/-! # Active labels and block sizes -/

noncomputable section
namespace FiniteMath.WalkExtra

open Finset Module
open scoped Classical

variable {m : ℕ} {B : Type} [Fintype B] {f : Fin m → B} {e : Fin m → Bool}

def active (V : Submodule ℝ (Fin m → ℝ)) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

omit [Fintype B] in
theorem active_iff (i : Fin m) : i ∈ active (glue f e) ↔ 2 ≤ fiber f (f i) := by
  rw [active, mem_filter, fiber, Nat.succ_le_iff, one_lt_card]
  simp only [mem_univ, true_and, mem_filter]
  constructor
  · intro h
    by_contra! hno
    refine h fun a b hab => ?_
    by_cases ha : a = i
    · subst a
      rw [hno b hab.symm i rfl]
    · have hb : b ≠ i := by
        rintro rfl
        exact ha (hno a hab b rfl)
      rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, mul_zero, mul_zero]
  · rintro ⟨a, ha, b, hb, hne⟩ h
    obtain ⟨j, hj, hji⟩ : ∃ j, f j = f i ∧ j ≠ i := by
      by_cases h' : a = i
      · exact ⟨b, hb, fun hbi => hne (h'.trans hbi.symm)⟩
      · exact ⟨a, ha, h'⟩
    have := h i j hj.symm
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hji, mul_zero, mul_one] at this
    exact unit_ne _ this

theorem fiber_total (f : Fin m → B) : ∑ b, fiber f b = m := by
  have h := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

omit [Fintype B] in
theorem fiber_pos (hf : Function.Surjective f) (b : B) : 1 ≤ fiber f b := by
  obtain ⟨i, hi⟩ := hf b
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

theorem relations (hf : Function.Surjective f) :
    finrank ℝ (glue f e) + ∑ b, (fiber f b - 1) = m := by
  rw [finrank_glue hf]
  have h : ∑ b, (1 + (fiber f b - 1)) = m := by
    refine (sum_congr rfl fun b _ => ?_).trans (fiber_total f)
    have := fiber_pos hf b
    omega
  rwa [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h

theorem active_card : (active (glue f e)).card = ∑ b with 2 ≤ fiber f b, fiber f b := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _), sum_filter]
  refine sum_congr rfl fun b _ => ?_
  split
  · next h =>
    rw [fiber]
    congr 1
    ext i
    simp only [mem_filter, active_iff, mem_univ, true_and]
    exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
  · next h =>
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hib
    exact h (hib ▸ (active_iff i).mp hi)

/-- The missing labels are counted by the excess of the blocks over pairs. -/
theorem active_excess (hf : Function.Surjective f) {k : ℕ} (hk : Fintype.card B + k = m) :
    (active (glue f e)).card + ∑ b, (fiber f b - 2) = 2*k ∧ ∑ b, (fiber f b - 1) = k := by
  have h1 := relations (e := e) hf
  rw [finrank_glue hf] at h1
  have h2 : ∑ b, (fiber f b - 1) = k := by omega
  refine ⟨?_, h2⟩
  rw [active_card, sum_filter, ← sum_add_distrib, ← h2, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have := fiber_pos hf b
  split <;> omega

theorem active_cases (hf : Function.Surjective f) {k : ℕ} (hk : Fintype.card B + k = m) :
    (active (glue f e)).card ≤ 2*k ∧
    ((active (glue f e)).card = 2*k ↔ ∀ b, fiber f b ≤ 2) ∧
    ((active (glue f e)).card + 1 = 2*k ↔
      (univ.filter fun b => fiber f b = 3).card = 1 ∧
      (univ.filter fun b => fiber f b = 2).card + 2 = k ∧ ∀ b, fiber f b ≤ 3) := by
  obtain ⟨h1, h2⟩ := active_excess (e := e) hf hk
  have three (h3 : ∀ b, fiber f b ≤ 3) :
      ∑ b, (fiber f b - 2) = (univ.filter fun b => fiber f b = 3).card ∧
      ∑ b, (fiber f b - 1) = (univ.filter fun b => fiber f b = 2).card +
        2 * (univ.filter fun b => fiber f b = 3).card := by
    constructor
    · rw [card_filter]
      refine sum_congr rfl fun b _ => ?_
      have := h3 b
      split <;> omega
    · rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      have := h3 b
      have := fiber_pos hf b
      split <;> split <;> omega
  refine ⟨by omega, ?_, ?_⟩
  · have hz : ∑ b, (fiber f b - 2) = 0 ↔ ∀ b, fiber f b ≤ 2 := by
      rw [sum_eq_zero_iff]
      simp only [mem_univ, true_implies, Nat.sub_eq_zero_iff_le]
    rw [← hz]; omega
  · constructor
    · intro h
      have hs : ∑ b, (fiber f b - 2) = 1 := by omega
      have h3 : ∀ b, fiber f b ≤ 3 := fun b => by
        have := single_le_sum (f := fun b => fiber f b - 2) (fun _ _ => Nat.zero_le _) (mem_univ b)
        omega
      obtain ⟨h4, h5⟩ := three h3
      refine ⟨by omega, by omega, h3⟩
    · rintro ⟨h4, h5, h3⟩
      obtain ⟨h6, h7⟩ := three h3
      omega

theorem active_kernel {N : Type} (A : Matrix N (Fin m) ℝ) (i : Fin m) :
    i ∈ active (LinearMap.ker A.mulVecLin) ↔ A.col i ≠ 0 := by
  rw [active, mem_filter]
  simp

/-- The same mass for a labelling that is not onto its index set. -/
theorem mass_image {b₀ : Type} [DecidableEq b₀] (p : ℝ) (f : Fin m → b₀) (e : Fin m → Bool) :
    massOf p (glue f e) = ∏ b ∈ univ.image f, ((1-2*p)^fiber f b + 2*p^fiber f b) := by
  let g : Fin m → univ.image f := fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩
  have hg : Function.Surjective g := by
    rintro ⟨b, hb⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact ⟨i, rfl⟩
  have he : glue f e = glue g e := by
    ext x
    simp only [mem_glue, g, Subtype.mk.injEq]
  have hs : ∀ b, fiber g b = fiber f b.1 := fun b => by
    unfold fiber
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, g, Subtype.ext_iff]
  rw [he, mass_glue p hg, ← prod_coe_sort (univ.image f)]
  exact prod_congr rfl fun b _ => by rw [hs]

theorem maximal_image {b₀ : Type} [DecidableEq b₀] {k : ℕ} (f : Fin m → b₀) (e : Fin m → Bool)
    (hk : (univ.image f).card + k = m) : Maximal k (glue f e) := by
  let g : Fin m → univ.image f := fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩
  have hg : Function.Surjective g := by
    rintro ⟨b, hb⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact ⟨i, rfl⟩
  have he : glue f e = glue g e := by
    ext x
    simp only [mem_glue, g, Subtype.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [he, finrank_glue hg, Fintype.card_coe, hk]
  · rw [he, card_signs hg, Fintype.card_coe]
    congr 1
    omega

end FiniteMath.WalkExtra
