module

public import Review.CubeSectionThresholdProof.WeightType
public import Review.CubeSectionProof.Sparsity

@[expose] public section

/-! # The order type of the section densities is at most `ω^ω + 1`

The densities of level `m` are sums of boundedly many powers `2^(-i)`, so they lie in one of the sets
`B_T` of Lemma 12.1. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionOrderType.Rank

open Finset Ordinal
open scoped Classical

/-- A sum of `l` numbers, each zero or a power of two below `2^k`, divided by `2^k`. -/
lemma sums_list {k : ℕ} (l : ℕ) {a : ℕ} (h : a ∈ CubeSections.sums k l) :
    ∃ E : List ℕ, E.length ≤ l ∧ (a:ℝ) / 2^k = (E.map ((1/2 : ℝ) ^ ·)).sum := by
  induction l generalizing a with
  | zero =>
    rw [CubeSections.sums, mem_singleton] at h
    exact ⟨[], le_rfl, by simp [h]⟩
  | succ l ih =>
    rw [CubeSections.sums] at h
    obtain ⟨⟨p, b⟩, hz, rfl⟩ := mem_image.mp h
    obtain ⟨hp, hb⟩ := mem_product.mp hz
    obtain ⟨E, hE, he⟩ := ih hb
    rcases mem_insert.mp hp with h0 | hp
    · change p = 0 at h0
      exact ⟨E, by omega, by simp only [h0, zero_add, he]⟩
    · obtain ⟨n, hn, h2⟩ := mem_image.mp hp
      change 2^n = p at h2
      have hnk : n ≤ k := Nat.le_of_lt_succ (mem_range.mp hn)
      refine ⟨(k-n) :: E, by simpa using hE, ?_⟩
      rw [List.map_cons, List.sum_cons, ← he, ← h2]
      push_cast
      rw [add_div]
      congr 1
      rw [div_pow, one_pow, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
        Nat.add_sub_cancel' hnk]

/-- A section by a `k`-plane has at most `2^k` points. -/
lemma size_le {k a : ℕ} (h : a ∈ linearSizes k) : a ≤ 2^k := by
  obtain ⟨n, V, o, hV, rfl⟩ := CubeSections.linear_subset k h
  obtain ⟨I, f, c, e, he, hI⟩ := CubeSections.project V
  obtain ⟨a, b, ha⟩ := CubeSections.coordinates V o c e he
  have hu : #(univ : Finset I) = k := by rw [Finset.card_univ, hI, hV]
  rw [ha, ← hu]
  exact CubeSections.solutions_le _ a b

/-- The number of ones that suffices for the densities of level `m`. -/
def ones (m : ℕ) : ℕ := CubeSections.length (2^m)

lemma density_mem {x : ℝ} (h : x ∈ sectionDensities) (hx : 0 < x) : x ∈ fewOnes (ones (level x)) := by
  rcases h with ⟨k, -, a, ha, rfl⟩ | h
  · have h1 : (a:ℝ) / 2^k ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast size_le ha
    have hd : 2^k ≤ 2^level ((a:ℝ) / 2^k) * a := by
      have := level_le hx
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at this
      exact_mod_cast this
    obtain ⟨E, hE, he⟩ := sums_list _
      (CubeSections.sparse_cover k (2^level ((a:ℝ) / 2^k)) ⟨CubeSections.linear_subset k ha, hd⟩)
    obtain ⟨S, hS, hs⟩ := few_list E (he ▸ h1)
    exact ⟨hx, h1, S, hS.trans hE, he.trans hs⟩
  · exact absurd h hx.ne'

lemma density_nonneg {x : ℝ} (h : x ∈ sectionDensities) : 0 ≤ x := by
  rcases h with ⟨k, -, a, -, rfl⟩ | h
  · positivity
  · exact (h : x = 0).ge

/-- The positive section densities have order type at most `ω^ω`. -/
theorem positive_bounded : Bounded {x ∈ sectionDensities | 0 < x} (ω ^ ω) := by
  refine Bounded.glue (X := {x ∈ sectionDensities | 0 < x}) level
    (fun x hx y _ h => level_anti hx.2 h) (o := fun m => ω ^ (ones m : Ordinal.{0})) (fun m => ?_)
    (fun n => (partialSum_lt (fun m => ?_) n).le)
  · refine (fewOnes_bounded (ones m)).mono ?_ le_rfl
    rintro x ⟨⟨hx, h0⟩, rfl⟩
    exact density_mem hx h0
  · exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _)

/-- The section densities with zero have order type at most `ω^ω + 1`. -/
theorem densities_bounded : Bounded sectionDensities (ω ^ ω + 1) := by
  obtain ⟨f, hf, hb⟩ := positive_bounded
  refine ⟨fun x => if 0 < x then f x else ω ^ ω, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have hy0 := (density_nonneg hx).trans_lt hxy
    change (if 0 < y then f y else ω ^ ω) < (if 0 < x then f x else ω ^ ω)
    rw [ite_eq_left hy0]
    split
    next h => exact hf ⟨hx, h⟩ ⟨hy, hy0⟩ hxy
    next => exact hb y ⟨hy, hy0⟩
  · change (if 0 < x then f x else ω ^ ω) < _
    split
    next h => exact (hb x ⟨hx, h⟩).trans_le le_self_add
    next => exact Order.lt_add_one_iff.mpr le_rfl

end FiniteMath.Verification.CubeSectionOrderType.Rank
