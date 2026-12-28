module

public import Review.BlocksNearProof.Bounded
public import Review.BlocksErrorProof.Main

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A linear comparison at two more sizes -/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace ChangingBlocks
namespace Near

variable {ι : Type*} [Fintype ι]

theorem size_one {b : ℕ} (hm : b < Fintype.card ι) {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ)
    (hν : isLaw ν) : labelled 1 μ ν ≤ Fintype.card ι * worst pooled b 1 μ ν := by
  have w := worst_nonneg (μ := μ) (ν := ν) pooled b 1
  have h1 := total_le (μ := μ) (ν := ν) (n := 1) (K := worst pooled b 1 μ ν) fun a ha => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, a i ≠ 0)
    obtain ⟨B, hB, c⟩ := Finset.exists_subset_card_eq (s := univ.erase i) (n := b) (by
      rw [Finset.card_erase_of_mem (mem_univ i), card_univ]; omega)
    refine Viol.moment_outside hμ hν ha.le c fun l hl => ?_
    have ne := Finset.ne_of_mem_erase (hB hl)
    have := Finset.add_sum_erase univ a (mem_univ i)
    have h2 := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨ne, mem_univ l⟩)
    omega
  have h2 := labelled_total hμ hν 1
  rw [pow_one] at h1
  have : 0 ≤ (Fintype.card ι : ℝ) * worst pooled b 1 μ ν := by positivity
  linarith

theorem small_case {b h : ℕ} (hb : 2 ≤ b) (hm : b < Fintype.card ι) (hh : 2 ≤ h)
    (hF : 2 * h < bound (Fintype.card ι) b) :
    b + 2 ≤ Fintype.card ι ∨ (Fintype.card ι = 3 ∧ b = 2 ∧ h = 2) := by
  by_cases e : b + 2 ≤ Fintype.card ι
  · exact Or.inl e
  · right
    have c : Fintype.card ι = b + 1 := by omega
    rw [c] at hF ⊢
    have := bound_compare (b+1) b hb (Nat.le_succ b)
    rw [Nat.add_sub_cancel_left] at this
    by_cases b2 : b = 2
    · subst b2
      have : bound (2+1) 2 = 6 := by simp [bound, Nat.factorial]
      omega
    · have h1 : ¬ 2^(1+1) < bound (b+1) b := fun k => by have := this.2.mp k; omega
      omega

theorem linear_near (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) (n : ℕ) (hn : max 1 (2*h-2) ≤ n) :
    ∃ C : ℝ, ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
      labelled n μ ν ≤ C * worst lost b n μ ν ∧ labelled n μ ν ≤ C * worst pooled b n μ ν := by
  suffices one : ∃ C : ℝ, ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
      labelled n μ ν ≤ C * worst pooled b n μ ν by
    obtain ⟨C, hC⟩ := one
    refine ⟨max C 0, fun μ ν hμ hν aμ => ?_⟩
    have : labelled n μ ν ≤ max C 0 * worst pooled b n μ ν := (hC μ ν hμ hν aμ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (worst_nonneg _ _ _))
    exact ⟨lost_too (le_max_right _ _) this, this⟩
  rcases Nat.lt_or_ge n (2*h) with lt | ge
  · rcases Nat.lt_or_ge h 2 with h1 | h2
    · have : n = 1 := by omega
      subst this
      exact ⟨Fintype.card ι, fun μ ν hμ hν _ => size_one hm hμ hν⟩
    · by_contra no
      push Not at no
      choose μ ν hμ hν aμ big using fun j : ℕ => no j
      have ex : ∀ j, ∃ U : Fin h → ι → ℝ, (∀ k, U k ∈ simplex ι) ∧ ∀ᵐ p ∂μ j, ∃ k, p = U k := by
        intro j
        obtain ⟨s, ns, cs, sp, es⟩ := (aμ j).points (hμ j)
        obtain ⟨U, U1, U2⟩ := exists_list ns cs
        exact ⟨U, fun k => sp _ (U1 k), es.mono fun p hp => U2 p hp⟩
      choose U U1 U2 using ex
      let V : Viol ι b h n := ⟨μ, ν, hμ, hν, U, U1, U2, big⟩
      exact V.false_of h2 hb hm.le hh (by omega) (small_case hb hm h2 hh)
  · obtain ⟨C, _, hC⟩ := comparison (ι := ι) b hb hm h h0 hh n
    exact ⟨C, fun μ ν hμ hν aμ => (hC ge μ ν hμ hν aμ).2⟩

end Near
end ChangingBlocks
