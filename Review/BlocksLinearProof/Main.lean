module

public import Review.BlocksLinearProof.Inverse
public import Review.BlocksLinearProof.Converse

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Reconstruction of labelled counts for arbitrary laws -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- The least number of blocks with equal counts over all vectors of counts with sum n. -/
def leastTies (ι : Type*) [Fintype ι] (b n : ℕ) : ℕ :=
  ⨅ a : {a : ι → ℕ // ∑ i, a i = n}, ties b a.1

theorem leastTies_le (b n : ℕ) {a : ι → ℕ} (ha : ∑ i, a i = n) : leastTies ι b n ≤ ties b a :=
  Nat.sInf_le ⟨⟨a, ha⟩, rfl⟩

theorem leastTies_pos {b n : ℕ} (hb : 2 ≤ b) (hn : n < degree (Fintype.card ι) b) :
    0 < leastTies ι b n := by
  have ne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : degree (Fintype.card ι) b = 0 := by
      rw [Fintype.card_eq_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Nat.zero_add, Nat.div_eq_of_lt (Finset.mem_range.mp hj)]; rfl
    omega
  obtain ⟨i⟩ := ne
  have : Nonempty {a : ι → ℕ // ∑ i, a i = n} := ⟨⟨Pi.single i n, by simp⟩⟩
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty fun a : {a : ι → ℕ // ∑ i, a i = n} => ties b a.1)
  unfold leastTies iInf
  rw [← ha]
  simp only
  rw [ties_card (by omega)]
  obtain ⟨B, hB, t, ht⟩ := exists_tie hb hn a.2
  exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩, t, ht⟩⟩

theorem lost_constant (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (hn : n < degree (Fintype.card ι) b) :
    0 < leastTies ι b n ∧ ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν →
      labelled n μ ν ≤ (Fintype.card ι).choose b / leastTies ι b n * worst lost b n μ ν := by
  have pos := leastTies_pos (ι := ι) hb hn
  refine ⟨pos, fun μ ν hμ hν => ?_⟩
  have := lost_bound hμ hν (b := b) (by omega) fun a ha => leastTies_le b n ha
  have p : (0:ℝ) < leastTies ι b n := by exact_mod_cast pos
  rw [div_mul_eq_mul_div, le_div_iff₀ p]
  linarith

theorem few_trials_constant (b n : ℕ) (hm : b ≤ Fintype.card ι) (hn : n ≤ Fintype.card ι - b)
    (R : Kind ι) (hR : R = lost ∨ R = pooled) (μ ν : Measure (ι → ℝ)) (hμ : isLaw μ)
    (hν : isLaw ν) :
    labelled n μ ν ≤ (Fintype.card ι).choose b / (Fintype.card ι - n).choose b *
      worst R b n μ ν := by
  have p : (0:ℝ) < (Fintype.card ι - n).choose b := by
    exact_mod_cast Nat.choose_pos (by omega)
  have main : labelled n μ ν ≤ (Fintype.card ι).choose b / (Fintype.card ι - n).choose b *
      worst pooled b n μ ν := by
    have := pooled_bound hμ hν (b := b) (n := n)
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    linarith
  rcases hR with rfl | rfl
  · exact lost_too (by positivity) main
  · exact main

theorem linear_threshold (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (n : ℕ)
    (R : Kind ι) (hR : R = lost ∨ R = pooled) :
    (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → worst R b n μ ν = 0 → labelled n μ ν = 0) ↔
      n < degree (Fintype.card ι) b := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨μ, ν, hμ, hν, w, l⟩ := hidden_pair (ι := ι) b hb hm.le
    refine l n (not_lt.mp hn) (h μ ν hμ hν ?_)
    rcases hR with rfl | rfl
    · exact w n
    · exact le_antisymm ((worst_pooled_le_lost b n).trans (w n).le) (worst_nonneg _ _ _)
  · intro hn μ ν hμ hν w
    have zero : ∀ x : Fin n → ι, moment μ ν (count x) = 0 := by
      intro x
      obtain ⟨A, hA⟩ := linear_inverse b hb n hn R hR
      have sym : ∀ B x y, R B n x y → R B n y x := by
        rcases hR with rfl | rfl
        · exact fun B x y h => lost_symm h
        · exact fun B x y h i hi => (h i hi).symm
      have tr : ∀ B x y z, R B n x y → R B n y z → R B n x z := by
        rcases hR with rfl | rfl
        · rintro B x y z ⟨σ, o, h⟩ ⟨τ, o', h'⟩
          refine ⟨τ.trans σ, fun i hi => ?_, fun i => ?_⟩
          · rw [Equiv.trans_apply, o' i hi, o i hi]
          · rw [Equiv.trans_apply, h, h']
        · exact fun B x y z h h' i hi => (h i hi).trans (h' i hi)
      have same : ∀ B : Finset ι, B.card = b → ∀ y : Fin n → ι,
          ∫ p, chance R B y p ∂μ = ∫ p, chance R B y p ∂ν := by
        intro B hB y
        have r : readable R B (univ.filter fun z => R B n y z) := by
          intro u v h
          simp only [Finset.mem_filter, mem_univ, true_and]
          exact ⟨fun a => tr B y u v a h, fun a => tr B y v u a (sym B u v h)⟩
        have h1 := (le_distance (μ := μ) (ν := ν) r).trans
          ((distance_le_worst R hB n).trans w.le)
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
      have h1 := hA x μ hμ
      rw [Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun y _ => by
        rw [same B (Finset.mem_powersetCard.mp hB).2 y], ← hA x ν hν] at h1
      simp only [chance_kept, integral_const_mul] at h1
      exact sub_eq_zero.mpr (mul_left_cancel₀ (size_kept ∅ x) h1)
    have := labelled_total hμ hν n
    unfold total at this
    simp only [zero, abs_zero, Finset.sum_const_zero] at this
    linarith

end ChangingBlocks
