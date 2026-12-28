module

public import Review.MarginLowRankProof.Answer
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # The smallest rank at density one half, and its logarithmic growth -/

noncomputable section
namespace MarginLower
open Finset Matrix MarginLowRank MarginLowRank.Answer
open scoped Classical

/-- Every regular table of density strictly between zero and one has rank at least two. -/
lemma two_le_rank {m n a c : ℕ} (hm : 0 < m) (a0 : 0 < a) (an : a < n) (c0 : 0 < c)
    {X : Fin m → Fin n → Bool} (h : Regular a c X) : 2 ≤ (real X).rank := by
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨j, hj⟩ : ∃ j, X i₀ j = true := by
    by_contra h'
    push Not at h'
    have := h.1 i₀
    rw [filter_eq_empty_iff.2 fun j _ => h' j, card_empty] at this
    omega
  obtain ⟨j', hj'⟩ : ∃ j, ¬ X i₀ j = true := by
    by_contra h'
    push Not at h'
    have := h.1 i₀
    rw [filter_true_of_mem fun j _ => h' j, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨i, hi⟩ : ∃ i, X i j' = true := by
    by_contra h'
    push Not at h'
    have := h.2 j'
    rw [filter_eq_empty_iff.2 fun j _ => h' j, card_empty] at this
    omega
  have d : ((real X).submatrix ![i₀, i] ![j, j']).det ≠ 0 := by
    rw [det_fin_two]
    simp [real, hj, hj', hi]
  have r := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 d))
  rw [Fintype.card_fin] at r
  exact r.ge.trans (rank_submatrix_le _ _ _)

theorem minRank_half {m n a c : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (ha : (a : ℝ) = 1 / 2 * n)
    (hc : (c : ℝ) = 1 / 2 * m) : minRank m n a c = 2 := by
  have en : n = 2 * a := by
    have : (n : ℝ) = 2 * a := by linarith
    exact_mod_cast this
  have em : m = 2 * c := by
    have : (m : ℝ) = 2 * c := by linarith
    exact_mod_cast this
  let X : Fin m → Fin n → Bool := fun i j => decide ((i : ℕ) < c ↔ (j : ℕ) < a)
  have cnt : ∀ N b : ℕ, N = 2 * b → ∀ q : Prop, #{j : Fin N | (q ↔ (j : ℕ) < b)} = b := by
    intro N b h q
    have h1 : #{j : Fin N | (j : ℕ) < b} = b := by rw [Fin.card_filter_val_lt]; omega
    by_cases hq : q
    · simp only [hq, true_iff]; exact h1
    · simp only [hq, false_iff]
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun j => (j : ℕ) < b)
      rw [card_univ, Fintype.card_fin] at this
      omega
  have reg : Regular a c X := by
    constructor
    · intro i; simp only [X, decide_eq_true_eq]; convert cnt n a en ((i : ℕ) < c)
    · intro j; simp only [X, decide_eq_true_eq, iff_comm (b := (j : ℕ) < a)]; convert cnt m c em ((j : ℕ) < a)
  have rows : #(univ.image X) ≤ 2 := by
    refine (card_le_card (t := {(fun j : Fin n => decide ((j : ℕ) < a)), fun j : Fin n => decide (¬ (j : ℕ) < a)}) ?_).trans card_le_two
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [mem_insert, mem_singleton]
    by_cases hi : (i : ℕ) < c
    · left; funext j; by_cases hj : (j : ℕ) < a <;> simp [X, hi, hj]
    · right; funext j; by_cases hj : (j : ℕ) < a <;> simp [X, hi, hj]
  have low : ∀ Y : Fin m → Fin n → Bool, Regular a c Y → 2 ≤ (real Y).rank := fun Y h =>
    two_le_rank (by omega) (by omega) (by omega) (by omega) h
  apply le_antisymm
  · exact (minRank_le_rank X ((reg_same _ _ _).1 reg)).trans ((rank_le_rows X).trans rows)
  · refine le_csInf ⟨_, X, reg, rfl⟩ ?_
    rintro r ⟨Y, h, rfl⟩
    exact low Y h

/-- The smallest rank is at most logarithmic. -/
theorem minRank_growth {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ C : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → (minRank m n a c : ℝ) ≤ C * Real.log m := by
  refine ⟨2 * (4 * (⌈2 / η⌉₊ : ℝ) + 1), fun m n hm hmn p p1 p2 a c ha hc => ?_⟩
  have h := minRank_log hη hη1 p1 p2 (by omega : 0 < n) ha hc
  have mr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have l2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lm : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) mr
  have k : (Nat.log 2 m : ℝ) * (1 / 2) ≤ Real.log m := by
    calc (Nat.log 2 m : ℝ) * (1 / 2) ≤ Nat.log 2 m * Real.log 2 := by gcongr
      _ = Real.log (2 ^ Nat.log 2 m) := (Real.log_pow _ _).symm
      _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have h' : (minRank m n a c : ℝ) ≤ 3 * (⌈2 / η⌉₊ : ℝ) + ((⌈2 / η⌉₊ : ℝ) + 1) * Nat.log 2 m := by
    have : (minRank m n a c : ℝ) ≤ (bufferSize η m : ℕ) := by exact_mod_cast h
    unfold bufferSize at this; push_cast at this; exact this
  have C0 : (0 : ℝ) ≤ ⌈2 / η⌉₊ := Nat.cast_nonneg _
  have s1 : ((⌈2 / η⌉₊ : ℝ) + 1) * Nat.log 2 m ≤ (⌈2 / η⌉₊ + 1) * (2 * Real.log m) := by gcongr; linarith
  have s2 : 3 * (⌈2 / η⌉₊ : ℝ) * 1 ≤ 3 * ⌈2 / η⌉₊ * (2 * Real.log m) := by gcongr; linarith
  linarith

end MarginLower
