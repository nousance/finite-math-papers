module

public import Review.NearFair.Analytic.Circuits
public import Review.NearFair.Analytic.FrameSmallBall
public import Review.NearFair.ZeroPatterns

@[expose] public section

/-! # Nonzero relations on a bounded set of sign rows

Equal absolute coefficient values normalize to an actual balanced circuit.
Every other relation has two unequal nonzero absolute values, exactly the
condition used by the two-coefficient cube-count bound. -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair

noncomputable section

def HasUnequalMagnitudeRelation {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∃ a : Fin m → ℝ, (∀ j, (∑ i, a i * signMatrixRect W i j) = 0) ∧
    ∃ i j, a i ≠ 0 ∧ a j ≠ 0 ∧ |a i| ≠ |a j|

theorem relation_unequal_or_balanced {m n : ℕ} (W : Fin m → Fin n → Bool)
    (a : Fin m → ℝ) (ha : a ≠ 0)
    (hrel : ∀ j, (∑ i, a i * signMatrixRect W i j) = 0) :
    HasUnequalMagnitudeRelation W ∨
      ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ HasBalancedCircuit k W := by
  classical
  by_cases hu : ∃ i j, a i ≠ 0 ∧ a j ≠ 0 ∧ |a i| ≠ |a j|
  · exact Or.inl ⟨a, hrel, hu⟩
  · right
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    let S : Finset (Fin m) := univ.filter (fun j => a j ≠ 0)
    let e := subsetEmbedding S
    let c : ℝ := |a i|
    have hc : c ≠ 0 := abs_ne_zero.mpr hi
    have habs (j : Fin m) (hj : a j ≠ 0) : |a j| = c := by
      by_contra h
      exact hu ⟨j, i, hj, hi, h⟩
    let σ : Fin S.card → Bool := fun j => decide (a (e j) < 0)
    have hcoef (j : Fin S.card) : a (e j) = c * copySign (σ j) := by
      have hj : a (e j) ≠ 0 := (mem_filter.mp (subsetEmbedding_mem S j)).2
      have he := habs (e j) hj
      by_cases hn : a (e j) < 0
      · simp only [abs_of_neg hn] at he
        simp only [σ, decide_eq_true hn, copySign, ite_true]
        linarith only [he]
      · have hp : 0 ≤ a (e j) := le_of_not_gt hn
        simp only [abs_of_nonneg hp] at he
        simpa [σ, hn, copySign] using he
    have hcardpos : 0 < S.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hcardle : S.card ≤ m := (card_le_card (filter_subset _ _)).trans_eq (card_fin m)
    refine ⟨S.card, hcardpos, hcardle, e, σ, ?_⟩
    intro j
    have hsum : c * (∑ l, copySign (σ l) * signMatrixRect W (e l) j) = 0 := by
      calc c * (∑ l, copySign (σ l) * signMatrixRect W (e l) j)
          = ∑ l, a (e l) * signMatrixRect W (e l) j := by
              rw [mul_sum]
              apply sum_congr rfl
              intro l _
              rw [hcoef l]
              ring
        _ = ∑ l ∈ S, a l * signMatrixRect W l j := sum_subsetEmbedding S (fun l => a l * signMatrixRect W l j)
        _ = ∑ l, a l * signMatrixRect W l j := by
              simp only [S, sum_filter]
              apply sum_congr rfl
              intro l _
              by_cases hl : a l = 0 <;> simp [hl]
        _ = 0 := hrel j
    exact (mul_eq_zero.mp hsum).resolve_left hc

theorem signInt_sum_count {k : ℕ} (v : Fin k → Bool) :
    (∑ i, signInt (v i)) =
      2 * (((univ : Finset (Fin k)).filter (fun i => v i)).card : ℤ) - k := by
  calc (∑ i, signInt (v i)) = ∑ i, (2 * (if v i then (1 : ℤ) else 0) - 1) := by
         apply sum_congr rfl
         intro i _
         cases v i <;> norm_num [signInt]
       _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp

theorem balancedCircuit_even {k m n : ℕ} (hn : 0 < n)
    {W : Fin m → Fin n → Bool} (h : HasBalancedCircuit k W) : Even k := by
  obtain ⟨e, σ, he⟩ := h
  have hcol := (balancedCircuitOn_iff_columnEvent e σ W).mp he ⟨0, hn⟩
  have hz : (∑ i, signInt (xor (σ i) (W (e i) ⟨0, hn⟩))) = 0 := by
    simpa [circuit] using hcol
  rw [signInt_sum_count] at hz
  have hk : k = 2 * ((univ : Finset (Fin k)).filter
      (fun i => xor (σ i) (W (e i) ⟨0, hn⟩))).card := by exact_mod_cast (by linarith only [hz])
  exact ⟨((univ : Finset (Fin k)).filter (fun i => xor (σ i) (W (e i) ⟨0, hn⟩))).card, by omega⟩

theorem noBalancedCircuit_two {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hp : NoProportionalRows (signMatrixRect W)) : ¬HasBalancedCircuit 2 W := by
  rintro ⟨e, σ, he⟩
  apply hp (e 0) (e 1) (e.injective.ne (by decide)) (-copySign (σ 0) * copySign (σ 1))
  funext j
  have hj := he j
  simp only [Fin.sum_univ_two] at hj
  change signMatrixRect W (e 0) j =
    (-copySign (σ 0) * copySign (σ 1)) * signMatrixRect W (e 1) j
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp [h0, h1, copySign] at hj ⊢ <;> linarith

/-- The dependent-head dichotomy for the second scale, without a minimality
assumption on the relation. -/
theorem relation_six_head_cases {m n : ℕ} (hm : m ≤ 6) (hn : 0 < n)
    (W : Fin m → Fin n → Bool) (hp : NoProportionalRows (signMatrixRect W))
    (hfour : ¬HasBalancedCircuit 4 W) (a : Fin m → ℝ) (ha : a ≠ 0)
    (hrel : ∀ j, (∑ i, a i * signMatrixRect W i j) = 0) :
    HasUnequalMagnitudeRelation W ∨ HasBalancedCircuit 6 W := by
  rcases relation_unequal_or_balanced W a ha hrel with hu | ⟨k, hk0, hkm, hk⟩
  · exact Or.inl hu
  · have heven := balancedCircuit_even hn hk
    have hcases : k = 2 ∨ k = 4 ∨ k = 6 := by
      obtain ⟨t, ht⟩ := heven
      omega
    rcases hcases with rfl | rfl | rfl
    · exact False.elim (noBalancedCircuit_two W hp hk)
    · exact False.elim (hfour hk)
    · exact Or.inr hk

/-- The dependent-head dichotomy for the third scale. -/
theorem relation_eight_head_cases {m n : ℕ} (hm : m ≤ 8) (hn : 0 < n)
    (W : Fin m → Fin n → Bool) (hp : NoProportionalRows (signMatrixRect W))
    (hfour : ¬HasBalancedCircuit 4 W) (hsix : ¬HasBalancedCircuit 6 W)
    (a : Fin m → ℝ) (ha : a ≠ 0)
    (hrel : ∀ j, (∑ i, a i * signMatrixRect W i j) = 0) :
    HasUnequalMagnitudeRelation W ∨ HasBalancedCircuit 8 W := by
  rcases relation_unequal_or_balanced W a ha hrel with hu | ⟨k, hk0, hkm, hk⟩
  · exact Or.inl hu
  · have heven := balancedCircuit_even hn hk
    have hcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by
      obtain ⟨t, ht⟩ := heven
      omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (noBalancedCircuit_two W hp hk)
    · exact False.elim (hfour hk)
    · exact False.elim (hsix hk)
    · exact Or.inr hk

end

end FiniteMath.NearFair.Analytic
