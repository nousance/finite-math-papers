module

public import Review.ExpansionProof.SignLaw
public import Review.ExpansionProof.Deletion
public import Review.RareZero.Rounding.Ternary

@[expose] public section

/-! # Boolean counting forms of the fair probabilities and concentration function -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Finset _root_.RareZero
open scoped Classical

variable {n : ℕ}

theorem sign_count (n : ℕ) (P : ℕ → Prop) :
    prob 0 (1/2) (1/2) (fun x : Sample n n => P (realMat x).rank) =
      (((univ : Finset (SignArray n n)).filter fun y => P (signMatrix y).rank).card : ℝ) /
        2^(n*n) := by
  rw [prob_fair_eq_card]
  simp only [realMat_signSample]

theorem sign_square_count (hn : 0 < n) :
    prob 0 (1/2) (1/2) (fun x : Sample n n => ¬full (mat x) ∧ pairFree x) =
      (((univ : Finset (SignArray n n)).filter fun y =>
        (signMatrix y).rank < n ∧
        (∀ j k : Fin n, j ≠ k → (∃ i, y i j ≠ y i k) ∧ (∃ i, y i j = y i k)) ∧
        (∀ i k : Fin n, i ≠ k → (∃ j, y i j ≠ y k j) ∧ (∃ j, y i j = y k j))).card : ℝ) /
        2^(n*n) := by
  rw [prob_fair_eq_card]
  congr 3
  ext y
  have hiff : ¬full (mat (signSample y)) ↔ (signMatrix y).rank < n := by
    rw [full_iff_real_rank_eq]
    change (realMat (signSample y)).rank ≠ n ↔ _
    rw [realMat_signSample, lt_iff_le_and_ne, and_iff_right (Matrix.rank_le_height _)]
  simp only [mem_filter, hiff, pairFree_signSample _ hn hn]

private def embed (b : Fin n → Bool) : Fin n → Option Bool := fun i => some (b i)

private theorem embed_injective : Function.Injective (embed (n := n)) :=
  fun _ _ h => funext fun i => Option.some.inj (congrFun h i)

private theorem ternary_fair_count (P : (Fin n → Option Bool) → Prop) :
    Tikhomirov.prob (ternaryVec 0 (Fin n)) P =
      (((univ : Finset (Fin n → Bool)).filter fun y => P (embed y)).card : ℝ) / 2^n := by
  let S := univ.image (embed (n := n))
  have hzero (v : Fin n → Option Bool) (hv : v ∉ S) : ternaryVec 0 (Fin n) v = 0 := by
    by_cases h : ∃ i, v i = none
    · obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by rw [hi]; rfl)
    · push Not at h
      let b := fun i => (v i).getD false
      have he : embed b = v := by
        funext i
        specialize h i
        cases hi : v i with
        | none => exact (h hi).elim
        | some a => simp [embed, b, hi]
      exact (hv (mem_image.mpr ⟨b, mem_univ _, he⟩)).elim
  have hw (b : Fin n → Bool) : ternaryVec 0 (Fin n) (embed b) = 1/2^n := by
    simp only [ternaryVec, Tikhomirov.piW, embed, ternary_some, sub_zero,
      prod_const, card_univ, Fintype.card_fin, one_div_pow]
  rw [Tikhomirov.prob, ← sum_subset (subset_univ S)
    (fun v _ hv => by rw [hzero v hv, zero_mul])]
  rw [show S = _ from rfl, sum_image embed_injective.injOn]
  simp only [hw, Tikhomirov.ind, mul_ite, mul_one, mul_zero,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]

theorem levy_fair_count (x : Fin n → ℝ) (t : ℝ) :
    ternaryLevy 0 x t = ⨆ z : ℝ,
      (((univ : Finset (Fin n → Bool)).filter fun b =>
        |(∑ i, (if b i then (1:ℝ) else -1) * x i) - z| ≤ t).card : ℝ) / 2^n := by
  have hsum (b : Fin n → Bool) :
      ternarySum x (embed b) = ∑ i, (if b i then (1:ℝ) else -1) * x i := by
    refine sum_congr rfl fun i _ => ?_
    cases hi : b i <;> simp [embed, hi]
  rw [ternaryLevy, Tikhomirov.levy]
  refine iSup_congr fun z => ?_
  rw [ternary_fair_count]
  simp only [hsum]

end FiniteMath.Boundary.Converse
end
