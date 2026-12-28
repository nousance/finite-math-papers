module

public import FiniteMath.ExactWalk.CountingRank

@[expose] public section

/-!
# An exponential moment from mask counts

An atom bound applies twice to each pair. On a fixed mask the rank
increment reduces the number of possible pairs by the same power of two
that appears in the exponential moment.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t h m : ℕ}

private lemma counting_one_mask (C : Matrix (Fin t) J ℝ) (μ : (J → Bit) → ℝ)
    (S : ℝ) (hcard : Fintype.card J = t + h) (hrank : C.rank = t)
    (hatom : ∀ x, μ x ≤ S / 2 ^ h)
    (b : Fin t → ℝ) (hb : ∀ x, 0 < μ x → C *ᵥ vec x = b)
    (s : J → Bit) (P : Finset ((J → Bit) × (J → Bit)))
    (hP : ∀ z ∈ P, z.1 + z.2 = s ∧ 0 < μ z.1 ∧ 0 < μ z.2) :
    (∑ z ∈ P, μ z.1 * μ z.2 * (2 : ℝ) ^ (extra C (z.1 + z.2) + h)) ≤ S ^ 2 := by
  have hsize : (P.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card J - (stack C s).rank) := by
    exact_mod_cast counting_mask_card C b s P (by
      intro z hz
      obtain ⟨he, hx, hy⟩ := hP z hz
      exact ⟨he, hb _ hx, hb _ hy⟩)
  have htop := (stack C s).rank_le_card_width
  have hbot : C.rank ≤ (stack C s).rank :=
    (stack C s).rank_submatrix_le (Sum.inl : Fin t → Fin t ⊕ Fin t) id
  have hsum : Fintype.card J - (stack C s).rank + (extra C s + h) = h + h := by
    unfold extra
    omega
  calc
    _ ≤ ∑ _z ∈ P, (S / 2 ^ h) ^ 2 * (2 : ℝ) ^ (extra C s + h) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨he, hx, hy⟩ := hP z hz
      rw [he, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hatom _) (hatom _) hy.le (hx.le.trans (hatom _))) (by positivity)
    _ = (P.card : ℝ) * ((S / 2 ^ h) ^ 2 * (2 : ℝ) ^ (extra C s + h)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (Fintype.card J - (stack C s).rank) *
        ((S / 2 ^ h) ^ 2 * (2 : ℝ) ^ (extra C s + h)) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = S ^ 2 := by
      rw [mul_left_comm, ← pow_add, hsum, pow_add, ← sq, div_pow]
      exact div_mul_cancel₀ _ (by positivity)

/-- A uniform atom bound and a bound on the number of masks control the
exponential moment of the rank increment for two independent patterns. -/
theorem counting_exponential (C : Matrix (Fin t) J ℝ) (μ : (J → Bit) → ℝ)
    (S : ℝ) (hcard : Fintype.card J = t + h) (hrank : C.rank = t)
    (hnonneg : ∀ x, 0 ≤ μ x)
    (hatom : ∀ x, μ x ≤ S / 2 ^ h)
    (haff : ∃ b, ∀ x, 0 < μ x → C *ᵥ vec x = b)
    (hmasks : (masks μ).card ≤ 2 ^ m) :
    (∑ x, ∑ y, μ x * μ y * (2 : ℝ) ^ (extra C (x + y) + h)) ≤ S ^ 2 * 2 ^ m := by
  obtain ⟨b, hb⟩ := haff
  let U := univ.filter fun x => 0 < μ x
  let W := U ×ˢ U
  let key := fun z : (J → Bit) × (J → Bit) => z.1 + z.2
  let f := fun z : (J → Bit) × (J → Bit) => μ z.1 * μ z.2 * (2 : ℝ) ^ (extra C (key z) + h)
  have hsupport : (∑ z ∈ W, f z) = ∑ z, f z := by
    refine sum_subset (subset_univ W) ?_
    intro z _ hz
    by_cases hx : 0 < μ z.1
    · have hy : ¬ 0 < μ z.2 := fun h' => hz (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, mem_filter.mpr ⟨mem_univ _, h'⟩⟩)
      have hzero := le_antisymm (not_lt.mp hy) (hnonneg z.2)
      simp [f, hzero]
    · have hzero := le_antisymm (not_lt.mp hx) (hnonneg z.1)
      simp [f, hzero]
  have hmaps : ∀ z ∈ W, key z ∈ masks μ := fun z hz => mem_image_of_mem key hz
  calc
    _ = ∑ z ∈ W, f z := by rw [hsupport, Fintype.sum_prod_type]
    _ = ∑ s ∈ masks μ, ∑ z ∈ W with key z = s, f z :=
      (sum_fiberwise_of_maps_to hmaps f).symm
    _ ≤ ∑ _s ∈ masks μ, S ^ 2 := by
      refine sum_le_sum fun s _ => counting_one_mask C μ S hcard hrank hatom b hb s _ ?_
      intro z hz
      obtain ⟨hw, he⟩ := mem_filter.mp hz
      obtain ⟨hx, hy⟩ := mem_product.mp hw
      exact ⟨he, (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
    _ ≤ S ^ 2 * 2 ^ m := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmasks) (sq_nonneg _)

end LazyWalk.Exact
