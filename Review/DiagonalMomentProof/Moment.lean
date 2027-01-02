module

public import Review.DiagonalMomentProof.Pairs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # The exponential moment of a linear form in a regular table -/

set_option autoImplicit false

noncomputable section
namespace DiagonalMoment
open Finset
open DiagonalIdentities (Regular w)
open scoped Classical

variable {m n d e : ℕ}

/-- Two rows of B against the same two rows of W. -/
def cross (δ : ℝ) (B : Fin m → Fin n → ℝ) (H : Fin m → Fin n → Bool) (i j : Fin m) : ℝ :=
  ∑ l, (B i l - B j l) * (bit (H i l) - bit (H j l))

lemma cross_sum {δ : ℝ} (B : Fin m → Fin n → ℝ) (H : Fin m → Fin n → Bool) (c : ∀ l, ∑ i, w δ H i l = 0) :
    ∑ i, ∑ j with i < j, cross δ B H i j = m * ∑ i, ∑ l, B i l * w δ H i l := by
  have h := DiagonalIdentities.half (f := cross δ B H)
    (fun i j => sum_congr rfl fun l _ => by ring) (fun i => by simp [cross])
  have p : ∀ l, ∑ i, ∑ j, (B i l - B j l) * (bit (H i l) - bit (H j l)) = 2 * (m * ∑ i, B i l * w δ H i l) := by
    intro l
    have q : ∀ i j, (B i l - B j l) * (bit (H i l) - bit (H j l)) =
        B i l * w δ H i l + B j l * w δ H j l - B i l * w δ H j l - B j l * w δ H i l := by
      intro i j; unfold w bit; ring
    simp only [q, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, B i l * (m : ℝ) * w δ H i l = m * ∑ i, B i l * w δ H i l := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [mul_zero, zero_mul, sub_zero, this, ← mul_assoc]
    linarith
  have : ∑ i, ∑ j, cross δ B H i j = 2 * (m * ∑ i, ∑ l, B i l * w δ H i l) := by
    unfold cross
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm, sum_congr rfl fun l _ => p l, ← mul_sum, ← mul_sum]
    congr 2; exact sum_comm
  linarith

/-- The unordered pairs, split by their sum. -/
lemma cyclic [NeZero m] (f : Fin m → Fin m → ℝ) :
    ∑ c : Fin m, ∑ i with i < c - i, f i (c - i) = ∑ i, ∑ j with i < j, f i j := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  exact Equiv.sum_comp (Equiv.subRight i) fun j => if i < j then f i j else 0

lemma norm_pairs (s : Fin m → Fin m) (hs : ∀ i, s (s i) = i) (B : Fin m → Fin n → ℝ) :
    ∑ i with i < s i, ∑ l, (B i l - B (s i) l) ^ 2 ≤ 2 * ∑ i, ∑ l, B i l ^ 2 := by
  set S : Finset (Fin m) := univ.filter fun i => i < s i with hS
  have inj : Set.InjOn s (S : Set (Fin m)) := fun a _ b _ h => by rw [← hs a, h, hs]
  have disj : Disjoint S (S.image s) := by
    rw [disjoint_left]; intro a ha hb
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 hb').2
    rw [hs] at h1; exact absurd h1 h2.not_gt
  calc _ ≤ ∑ i ∈ S, 2 * (∑ l, B i l ^ 2 + ∑ l, B (s i) l ^ 2) := by
        apply sum_le_sum; intro i _
        rw [← sum_add_distrib, mul_sum]
        apply sum_le_sum; intro l _
        nlinarith [sq_nonneg (B i l + B (s i) l)]
    _ = 2 * ∑ i ∈ S ∪ S.image s, ∑ l, B i l ^ 2 := by
        rw [← mul_sum, sum_union disj, sum_image inj, sum_add_distrib]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem moment (t : ℝ) (B : Fin m → Fin n → ℝ) :
    ∑ H ∈ tables m n d e, Real.exp (t * ∑ i, ∑ l, B i l * w (d / n) H i l) ≤
      #(tables m n d e) * Real.exp (2 * t ^ 2 * ∑ i, ∑ l, B i l ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : NeZero m := ⟨hm.ne'⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have inv : ∀ c i : Fin m, c - (c - i) = i := fun c i => sub_sub_cancel c i
  -- one involution
  have one : ∀ c : Fin m, ∑ H ∈ tables m n d e, Real.exp (t * ∑ i with i < c - i, cross (d / n) B H i (c - i)) ≤
      #(tables m n d e) * Real.exp (2 * t ^ 2 * ∑ i, ∑ l, B i l ^ 2) := by
    intro c
    have := many (d := d) (e := e) (fun i => c - i) (inv c) (fun i l => t * (B i l - B (c - i) l)) (univ.filter fun i => i < c - i)
      (fun i hi => (mem_filter.1 hi).2)
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · apply sum_congr rfl; intro H _
      congr 1
      rw [mul_sum]
      apply sum_congr rfl; intro i _
      unfold cross; rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    · have := norm_pairs (fun i => c - i) (inv c) B
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.2
      simp only [mul_pow, ← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
  -- Jensen
  have jen : ∀ H ∈ tables m n d e, Real.exp (t * ∑ i, ∑ l, B i l * w (d / n) H i l) ≤
      ∑ c : Fin m, (m : ℝ)⁻¹ * Real.exp (t * ∑ i with i < c - i, cross (d / n) B H i (c - i)) := by
    intro H hH
    have h : Regular d e H := by simpa [tables] using hH
    have cz : ∀ l, ∑ i, w (d / n) H i l = 0 := fun l => DiagonalIdentities.col_zero h (Fin.pos l) l
    have := convexOn_exp.map_sum_le (t := (univ : Finset (Fin m))) (w := fun _ => (m : ℝ)⁻¹)
      (p := fun c => t * ∑ i with i < c - i, cross (d / n) B H i (c - i)) (fun _ _ => by positivity)
      (by simp [m0.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    rw [← mul_sum, ← mul_sum, cyclic, cross_sum B H cz]
    field_simp
  refine (sum_le_sum jen).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  calc _ ≤ (m : ℝ)⁻¹ * ∑ _c : Fin m, (#(tables m n d e) * Real.exp (2 * t ^ 2 * ∑ i, ∑ l, B i l ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum fun c _ => one c
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ m0.ne', one_mul]

end DiagonalMoment
