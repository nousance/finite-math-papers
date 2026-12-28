module

public import Review.ExpansionProof.Law

@[expose] public section

/-! # Uniform gaps for tests on boundedly many entries

At fixed arity there are finitely many tests on ternary words. Their masses
are continuous functions of the zero weight and the sign bias. The extra
real coordinate records the size of a common strict gap below the cutoff.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Strips

open Finset Filter Topology
open scoped Classical

variable {j : ℕ}

def wordMass (r p b : ℝ) (P : Word j → Prop) : ℝ :=
  ∑ y, if P y then colMass r p b y else 0

private theorem continuous_mass (P : Word j → Prop) :
    Continuous fun x : ℝ × ℝ × ℝ =>
      wordMass x.1 (pos x.1 x.2.1) (neg x.1 x.2.1) P := by
  unfold wordMass
  refine continuous_finsetSum _ fun y _ => ?_
  by_cases hy : P y
  · simp only [hy, ite_true, colMass]
    refine continuous_finsetProd _ fun i _ => ?_
    generalize y i = a
    fin_cases a
    · exact continuous_fst
    · exact (continuous_const.sub continuous_fst).mul
        (continuous_const.add continuous_snd.fst)
    · exact (continuous_const.sub continuous_fst).mul
        (continuous_const.sub continuous_snd.fst)
  · simp only [hy, ite_false]
    exact continuous_const

theorem finite_gap (B : ℝ) (hB : 0 < B) (S : ℕ) :
    ∃ γ η : ℝ, 0 < γ ∧ γ < B ∧ 0 < η ∧
      ∀ (k : ℕ), k ≤ S → ∀ (P : Word k → Prop), wordMass 0 (1/2) (1/2) P < B →
        ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ η → |δ| ≤ η →
          wordMass ρ (pos ρ δ) (neg ρ δ) P ≤ γ := by
  have hgap : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0),
      ∀ k : Fin (S+1), ∀ P : Word k.val → Prop, wordMass 0 (1/2) (1/2) P < B →
        wordMass x.1 (pos x.1 x.2.1) (neg x.1 x.2.1) P < B - x.2.2 := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun P =>
      eventually_all.mpr fun hP => ?_
    have hright : Continuous fun x : ℝ × ℝ × ℝ => B - x.2.2 :=
      continuous_const.sub continuous_snd.snd
    apply (continuous_mass P).continuousAt.eventually_lt hright.continuousAt
    simpa only [pos, neg, sub_zero, add_zero, one_mul] using hP
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hgap
  let η := min (ε / 2) (B / 2)
  have hη : 0 < η := by unfold η; positivity
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hηB : η < B := (min_le_right _ _).trans_lt (half_lt_self hB)
  refine ⟨B - η, η, sub_pos.mpr hηB, sub_lt_self B hη, hη, ?_⟩
  intro k hk P hP ρ δ hρ hρη hδ
  have hd : dist (ρ, δ, η) ((0, 0, 0) : ℝ × ℝ × ℝ) < ε := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hρ,
      abs_of_pos hη, max_lt_iff]
    exact ⟨hρη.trans_lt hηε, hδ.trans_lt hηε, hηε⟩
  exact (he hd ⟨k, Nat.lt_succ_of_le hk⟩ P hP).le

/-- Omitting a fixed number of trials is harmless after enlarging the base. -/
theorem pow_sub_eventually {u v : ℝ} (hu : 0 < u) (huv : u < v) (S : ℕ) :
    ∀ᶠ t : ℕ in atTop, u ^ (t - S) ≤ v ^ t := by
  have hv := hu.trans huv
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hu.le hv.le) ((div_lt_one hv).mpr huv)
  filter_upwards [h.eventually_lt_const (pow_pos hu S), eventually_ge_atTop S] with t ht hS
  rw [div_pow, div_lt_iff₀ (pow_pos hv t)] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hu S)
  rw [← pow_add, Nat.add_sub_of_le hS]
  exact ht.le

end FiniteMath.Boundary.Expansion.Strips
end
