module

public import Review.LostMoveProof.Moves

@[expose] public section

/-!
# The lemma on short moves and separated sets, with one constant for all blocks
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostMove
open LostSample LostTypes LostRisk LostStable

theorem disc_comm {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} (n : ℕ)
    (p q : Quotient (reportSetoid G n) → ℝ) : discrepancy G n p q = discrepancy G n q p := by
  simp only [discrepancy, abs_sub_comm]

theorem separated (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) (c₀ : ℝ) (c0 : 0 < c₀) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), LostLabels.largest c * (2*h-1) ≤ n →
    ∀ (μ ν : Measure (Types (LostLabels.renamings c))), IsProbabilityMeasure μ →
      IsProbabilityMeasure ν → LostPrinciple.atMost h μ → LostPrinciple.atMost h ν →
      ∀ A B : Set (Types (LostLabels.renamings c)), (∀ᵐ x ∂μ, x ∈ A ∪ B) → (∀ᵐ x ∂ν, x ∈ A ∪ B) →
      (∀ a ∈ A, ∀ x ∈ B, c₀ * (1/√n) ≤ typeDist _ a x) →
      |μ.real A - ν.real A| ≤ C * discrepancy _ n (law μ n) (law ν n) := by
  have pos (c : Fin m → Fin m) := largest_pos c ⟨0, by omega⟩
  choose C C0 hC using fun c : Fin m → Fin m => cut_mass c (pos c) hh
  set s := min 1 c₀ with hs
  have s0 : 0 < s := lt_min one_pos c0
  let B' (c : Fin m → Fin m) : ℝ := C c / s^(LostLabels.largest c * (2*h-1))
  have B0 (c) : 0 ≤ B' c := div_nonneg (C0 c) (by positivity)
  refine ⟨∑ c, B' c, fun c n hn μ ν pμ pν ⟨S₁, k₁, h₁⟩ ⟨S₂, k₂, h₂⟩ A B hA hB sep => ?_⟩
  have sing := singletons (block_separates (c := c) (pos c))
  have n1 : 1 ≤ n := le_trans (Nat.mul_pos (pos c) (by omega)) hn
  have n0 : (0:ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast n1)
  let S := (S₁ ∪ S₂).filter fun x => x ∈ A ∪ B
  let A' := S.filter fun x => x ∈ A
  have cS : S.card ≤ 2*h := (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (by omega))
  have hμ : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [h₁, hA] with x a b
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ a, b⟩
  have hν : ∀ᵐ x ∂ν, x ∈ S := by
    filter_upwards [h₂, hB] with x a b
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ a, b⟩
  have real (ρ : Measure (Types (LostLabels.renamings c))) [IsProbabilityMeasure ρ]
      (hρ : ∀ᵐ x ∂ρ, x ∈ S) : ∑ a ∈ A', ρ.real {a} = ρ.real A := by
    rw [sum_measureReal_singleton]
    refine measureReal_congr ?_
    filter_upwards [hρ] with x hx
    have e : x ∈ (A' : Set (Types (LostLabels.renamings c))) ↔ x ∈ A := by
      rw [Finset.mem_coe]
      exact ⟨fun h => ((Finset.mem_filter (p := fun x => x ∈ A)).mp h).2,
        fun h => (Finset.mem_filter (p := fun x => x ∈ A)).mpr ⟨hx, h⟩⟩
    exact e
  have r := hC c n hn μ ν pμ pν S A' cS hμ hν (Finset.filter_subset (fun x => x ∈ A) S) s s0 (min_le_left _ _)
    fun a ha x hx => by
      have xA : x ∉ A := fun k => by
        have h := (Finset.mem_sdiff.mp hx).2
        exact h (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, k⟩)
      have xS : x ∈ (S₁ ∪ S₂).filter fun x => x ∈ A ∪ B := (Finset.mem_sdiff.mp hx).1
      have xB : x ∈ B := ((Finset.mem_filter.mp xS).2).resolve_left xA
      refine min_le_min le_rfl ?_
      have := mul_le_mul_of_nonneg_left (sep a ((Finset.mem_filter (p := fun x => x ∈ A)).mp ha).2 x xB) n0.le
      calc c₀ = √n * (c₀ * (1/√n)) := by field_simp
        _ ≤ _ := this
  rw [Finset.sum_sub_distrib, real μ hμ, real ν hν] at r
  refine r.trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := B') (fun c _ => B0 c) (Finset.mem_univ c))
    (disc_nonneg _ _ _)

theorem goodCoupling_mono {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {n : ℕ}
    {μ ν : Measure (Types G)} {a b a' b' : ℝ} (h : goodCoupling n μ ν a b) (ha : a ≤ a') (hb : b ≤ b') :
    goodCoupling n μ ν a' b' := by
  obtain ⟨π, m, l, s⟩ := h
  exact ⟨π, m, l.trans (ENNReal.ofReal_le_ofReal ha), s.trans (ENNReal.ofReal_le_ofReal hb)⟩

theorem moves (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), LostLabels.largest c * (2*h-1) ≤ n →
    ∀ (μ ν : Measure (Types (LostLabels.renamings c))), IsProbabilityMeasure μ →
      IsProbabilityMeasure ν → LostPrinciple.atMost h μ → LostPrinciple.atMost h ν →
      goodCoupling n μ ν (C * discrepancy _ n (law μ n) (law ν n))
        (C * (1/√n * discrepancy _ n (law μ n) (law ν n)^(1/((LostLabels.largest c * (2*h-1) : ℕ):ℝ)))) ∧
      ∀ k, 1 ≤ k → k < h → LostPrinciple.atMost k μ ∨ LostPrinciple.atMost k ν →
        goodCoupling n μ ν (C * discrepancy _ n (law μ n) (law ν n))
          (C * (1/√n * discrepancy _ n (law μ n) (law ν n)^(1/((LostLabels.largest c * (2*k) : ℕ):ℝ)))) := by
  have pos (c : Fin m → Fin m) := largest_pos c ⟨0, by omega⟩
  have H1 (c : Fin m → Fin m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), LostLabels.largest c * (2*h-1) ≤ n →
        ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
        (_ : IsProbabilityMeasure ν) (S : Finset (Types (LostLabels.renamings c))), S.card ≤ 2*h →
        (∀ᵐ x ∂μ, x ∈ S) → (∀ᵐ x ∂ν, x ∈ S) →
        goodCoupling n μ ν (C * discrepancy _ n (law μ n) (law ν n))
          (C * (1/√n * discrepancy _ n (law μ n) (law ν n)^(1/((LostLabels.largest c * (2*h-1) : ℕ):ℝ)))) := by
    obtain ⟨C, C0, hC⟩ := cut_mass c (pos c) hh
    obtain ⟨C', C0', hC'⟩ := coupling_exists c (pos c) hh
      (Nat.mul_pos (pos c) (by omega : 0 < 2*h-1)) C0
    exact ⟨C', C0', fun n hn μ ν pμ pν S cS hμ hν => hC' n hn μ ν pμ pν S cS hμ hν
      fun A hA s s0 s1 cr => hC n hn μ ν pμ pν S A cS hμ hν hA s s0 s1 cr⟩
  have H2 (c : Fin m → Fin m) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ k → k < h → ∀ (n : ℕ),
        LostLabels.largest c * (2*h-1) ≤ n →
        ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
        (_ : IsProbabilityMeasure ν) (S S₁ : Finset (Types (LostLabels.renamings c))), S.card ≤ 2*h →
        S₁ ⊆ S → S₁.card ≤ k → ((∀ᵐ x ∂μ, x ∈ S₁) ∨ ∀ᵐ x ∂ν, x ∈ S₁) →
        (∀ᵐ x ∂μ, x ∈ S) → (∀ᵐ x ∂ν, x ∈ S) →
        goodCoupling n μ ν (C * discrepancy _ n (law μ n) (law ν n))
          (C * (1/√n * discrepancy _ n (law μ n) (law ν n)^(1/((LostLabels.largest c * (2*k) : ℕ):ℝ))))) := by
    by_cases hk : 1 ≤ k ∧ k < h
    · obtain ⟨C, C0, hC⟩ := cut_mass_any c (pos c) hk.1 hk.2
      obtain ⟨C', C0', hC'⟩ := coupling_exists c (pos c) hh
        (Nat.mul_pos (pos c) (by omega : 0 < 2*k)) C0
      refine ⟨C', C0', fun _ _ n hn μ ν pμ pν S S₁ cS sub c₁ small hμ hν =>
        hC' n hn μ ν pμ pν S cS hμ hν fun A hA s s0 s1 cr => ?_⟩
      rcases small with k | k
      · exact hC n hn μ ν pμ pν S S₁ A cS sub c₁ k hν hA s s0 s1 cr
      · have := hC n hn ν μ pν pμ S S₁ A cS sub c₁ k hμ hA s s0 s1 cr
        rw [disc_comm, ← abs_neg, ← Finset.sum_neg_distrib] at this
        simpa only [neg_sub] using this
    · exact ⟨0, le_rfl, fun a b => absurd ⟨a, b⟩ hk⟩
  choose C C0 hC using H1
  choose E E0 hE using H2
  refine ⟨∑ c, (C c + ∑ k ∈ range h, E c k), fun c n hn μ ν pμ pν ⟨S₁, k₁, h₁⟩ ⟨S₂, k₂, h₂⟩ => ?_⟩
  have le := Finset.single_le_sum (f := fun c => C c + ∑ k ∈ range h, E c k)
    (fun c _ => add_nonneg (C0 c) (Finset.sum_nonneg fun k _ => E0 c k)) (Finset.mem_univ c)
  have D0 : 0 ≤ discrepancy _ n (law μ n) (law ν n) := disc_nonneg _ _ _
  have cS : (S₁ ∪ S₂).card ≤ 2*h := (Finset.card_union_le _ _).trans (by omega)
  have hμ : ∀ᵐ x ∂μ, x ∈ S₁ ∪ S₂ := h₁.mono fun x hx => Finset.mem_union_left _ hx
  have hν : ∀ᵐ x ∂ν, x ∈ S₁ ∪ S₂ := h₂.mono fun x hx => Finset.mem_union_right _ hx
  refine ⟨?_, fun k k1 kh small => ?_⟩
  · have a : C c ≤ ∑ c, (C c + ∑ k ∈ range h, E c k) :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => E0 c k)).trans le
    exact goodCoupling_mono (hC c n hn μ ν pμ pν _ cS hμ hν)
      (mul_le_mul_of_nonneg_right a D0) (mul_le_mul_of_nonneg_right a (by positivity))
  · have a : E c k ≤ ∑ c, (C c + ∑ k ∈ range h, E c k) :=
      ((Finset.single_le_sum (f := E c) (fun k _ => E0 c k) (Finset.mem_range.mpr kh)).trans
        (le_add_of_nonneg_left (C0 c))).trans le
    have g : goodCoupling n μ ν (E c k * discrepancy _ n (law μ n) (law ν n))
        (E c k * (1/√n * discrepancy _ n (law μ n) (law ν n)^(1/((LostLabels.largest c * (2*k) : ℕ):ℝ)))) := by
      -- the small support inside the union of both supports
      rcases small with ⟨T, kT, hT⟩ | ⟨T, kT, hT⟩
      · refine hE c k k1 kh n hn μ ν pμ pν (S₁ ∪ S₂) ((S₁ ∪ S₂) ∩ T) cS Finset.inter_subset_left
          ((Finset.card_le_card Finset.inter_subset_right).trans kT) (.inl ?_) hμ hν
        filter_upwards [hμ, hT] with x a b using Finset.mem_inter.mpr ⟨a, b⟩
      · refine hE c k k1 kh n hn μ ν pμ pν (S₁ ∪ S₂) ((S₁ ∪ S₂) ∩ T) cS Finset.inter_subset_left
          ((Finset.card_le_card Finset.inter_subset_right).trans kT) (.inr ?_) hμ hν
        filter_upwards [hν, hT] with x a b using Finset.mem_inter.mpr ⟨a, b⟩
    exact goodCoupling_mono g (mul_le_mul_of_nonneg_right a D0)
      (mul_le_mul_of_nonneg_right a (by positivity))

end LostMove
