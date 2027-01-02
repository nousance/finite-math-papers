module

public import Review.NearFair.NearSparse.Hamming
public import Review.UniformCorank.NearFair

@[expose] public section

/-!
# From a short interval on most columns to a fixed low-entropy family

The scalar shift is arbitrary. Only the interval's length is used. The bad
column count follows from the actual squared Euclidean norm of the residual.
-/

namespace NearFair.NearSparse

open Finset Tikhomirov Compressible TailSmallBall

noncomputable section

def signValue (b : Bool) : ℝ := if b then 1 else -1

theorem signValue_injective : Function.Injective signValue := by
  intro a b h
  cases a <;> cases b <;> norm_num [signValue] at *

theorem signValue_opposite (b : Bool) : signValue (!b) = -signValue b := by
  cases b <;> norm_num [signValue]

theorem signValue_mem (b : Bool) : signValue b = 1 ∨ signValue b = -1 := by
  cases b <;> norm_num [signValue]

theorem mem_hammingBall_of_agree {n : ℕ} (c v : Fin n → Bool) (G : Finset (Fin n))
    (hcard : (Gᶜ.card : ℝ) ≤ (n : ℝ) / 100) (hag : ∀ i ∈ G, v i = c i) :
    v ∈ hammingBall c := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have hs : mismatch c v ⊆ Gᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hiG
    exact (mem_filter.mp hi).2 (hag i hiG)
  exact (Nat.cast_le.mpr (card_le_card hs)).trans hcard

theorem mem_nearConstant_of_constant {n : ℕ} (a : Fin n → Bool) (G : Finset (Fin n))
    (hcard : (Gᶜ.card : ℝ) ≤ (n : ℝ) / 100)
    (hc : ∀ i ∈ G, ∀ j ∈ G, signValue (a i) = signValue (a j)) :
    a ∈ nearConstant n := by
  have hex : ∃ b : Bool, ∀ i ∈ G, a i = b := by
    by_cases hG : G.Nonempty
    · obtain ⟨j, hj⟩ := hG
      exact ⟨a j, fun i hi => signValue_injective (hc i hi j hj)⟩
    · refine ⟨true, fun i hi => ?_⟩
      exact (hG ⟨i, hi⟩).elim
  obtain ⟨b, hb⟩ := hex
  cases b
  · apply mem_union_right
    exact mem_hammingBall_of_agree _ a G hcard hb
  · apply mem_union_left
    exact mem_hammingBall_of_agree _ a G hcard hb

theorem mem_nearPair_of_proportional {n : ℕ} (a b : Fin n → Bool) (G : Finset (Fin n))
    (hcard : (Gᶜ.card : ℝ) ≤ (n : ℝ) / 100) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hag : ∀ i ∈ G, signValue (b i) = σ * signValue (a i)) :
    b ∈ nearPair a := by
  rcases hσ with rfl | rfl
  · apply mem_union_left
    apply mem_hammingBall_of_agree _ b G hcard
    intro i hi
    apply signValue_injective
    simpa only [one_mul] using hag i hi
  · apply mem_union_right
    apply mem_hammingBall_of_agree _ b G hcard
    intro i hi
    apply signValue_injective
    rw [opposite, signValue_opposite]
    simpa only [neg_one_mul] using hag i hi

theorem short_interval_near_family {n : ℕ} (a b : Fin n → Bool) (G : Finset (Fin n))
    (hcard : (Gᶜ.card : ℝ) ≤ (n : ℝ) / 100) {α β lo hi : ℝ}
    (hα : (17 : ℝ) / 25 ≤ |α|) (hlen : hi - lo ≤ 1 / 10)
    (hI : ∀ j ∈ G, α * signValue (a j) + β * signValue (b j) ∈ Set.Icc lo hi) :
    a ∈ nearConstant n ∨ (β ≠ 0 ∧ b ∈ nearPair a) := by
  have hsigna := fun j (_ : j ∈ (G : Set (Fin n))) => signValue_mem (a j)
  have hsignb := fun j (_ : j ∈ (G : Set (Fin n))) => signValue_mem (b j)
  by_cases hα0 : 0 ≤ α
  · rw [abs_of_nonneg hα0] at hα
    rcases UniformCorank.sign_rows_constant_or_proportional (G : Set (Fin n))
      (fun j => signValue (a j)) (fun j => signValue (b j)) hα hlen hsigna hsignb hI with hc | hp
    · exact Or.inl (mem_nearConstant_of_constant a G hcard hc)
    · obtain ⟨hβ, σ, hσ, hag⟩ := hp
      exact Or.inr ⟨hβ, mem_nearPair_of_proportional a b G hcard σ hσ hag⟩
  · have hα' : (17 : ℝ) / 25 ≤ -α := by rwa [abs_of_neg (lt_of_not_ge hα0)] at hα
    have hlen' : -lo - -hi ≤ (1 : ℝ) / 10 := by linarith
    have hI' : ∀ j ∈ G, -α * signValue (a j) + -β * signValue (b j) ∈ Set.Icc (-hi) (-lo) := by
      intro j hj
      obtain ⟨h1, h2⟩ := hI j hj
      constructor <;> nlinarith
    rcases UniformCorank.sign_rows_constant_or_proportional (G : Set (Fin n))
      (fun j => signValue (a j)) (fun j => signValue (b j)) hα' hlen' hsigna hsignb hI' with hc | hp
    · exact Or.inl (mem_nearConstant_of_constant a G hcard hc)
    · obtain ⟨hβ, σ, hσ, hag⟩ := hp
      exact Or.inr ⟨neg_ne_zero.mp hβ, mem_nearPair_of_proportional a b G hcard σ hσ hag⟩

def badColumns {n : ℕ} (f : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun j => (1 : ℝ) / 20 < |f j|

theorem badColumns_card_le {n : ℕ} (f : Fin n → ℝ)
    (hf : l2norm f ≤ Real.sqrt (n : ℝ) / 200) :
    ((badColumns f).card : ℝ) ≤ (n : ℝ) / 100 := by
  have hnormsq : (l2norm f) ^ 2 = ∑ j, f j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsum : (∑ j, f j ^ 2) ≤ (n : ℝ) / 40000 := by
    have hn0 := Real.sqrt_nonneg (n : ℝ)
    have hf0 : 0 ≤ l2norm f := Real.sqrt_nonneg _
    nlinarith
  have hpoint : ∀ j ∈ badColumns f, (1 : ℝ) / 400 ≤ f j ^ 2 := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    nlinarith [sq_abs (f j)]
  have hsmall : ((badColumns f).card : ℝ) * (1 / 400) ≤ ∑ j, f j ^ 2 := by
    calc ((badColumns f).card : ℝ) * (1 / 400) = ∑ _j ∈ badColumns f, (1 / 400 : ℝ) := by simp
      _ ≤ ∑ j ∈ badColumns f, f j ^ 2 := sum_le_sum hpoint
      _ ≤ ∑ j, f j ^ 2 := sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  linarith

theorem residual_near_family {n : ℕ} (a b : Fin n → Bool) (f : Fin n → ℝ)
    {α β s : ℝ} (hα : (17 : ℝ) / 25 ≤ |α|)
    (hf : l2norm f ≤ Real.sqrt (n : ℝ) / 200)
    (heq : ∀ j, α * signValue (a j) + β * signValue (b j) = -s - f j) :
    a ∈ nearConstant n ∨ (β ≠ 0 ∧ b ∈ nearPair a) := by
  let G := (badColumns f)ᶜ
  have hcard : (Gᶜ.card : ℝ) ≤ (n : ℝ) / 100 := by
    dsimp [G]
    rw [compl_compl]
    exact badColumns_card_le f hf
  apply short_interval_near_family a b G hcard hα
    (lo := -s - 1 / 20) (hi := -s + 1 / 20) (by linarith)
  intro j hj
  have hfj : |f j| ≤ (1 : ℝ) / 20 := by
    have hnot := mem_compl.mp hj
    simpa only [badColumns, mem_filter, mem_univ, true_and, not_lt] using hnot
  obtain ⟨hlo, hhi⟩ := abs_le.mp hfj
  rw [heq]
  constructor <;> linarith

end

end NearFair.NearSparse
