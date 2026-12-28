module

public import Review.MarginGainProof.OneSet

@[expose] public section

/-! # The sum over the sets U

Outside a set of tables with an extra factor exp(-cn), k independent parity relations on at most
kW rows give k independent rational relations on at most kW rows. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood
open scoped Classical

/-- There are k independent rational relations with constant image on a set of at most kW rows. -/
def LocalRel {m n : ℕ} (k W : ℕ) (X : Table m n) : Prop :=
  ∃ U : Finset (Fin m), #U ≤ k * W ∧ k ≤ Module.finrank ℚ (rel (inner U X))

theorem shortage {η lam : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hl : 0 < lam) {k : ℕ} (k1 : 1 ≤ k) :
    ∃ c₀ > (0 : ℝ), ∃ α > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n W : ℕ, m₀ ≤ m → m ≤ n → lam * n ≤ m →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ⌊(m : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ W → (W : ℝ) ≤ α * m / Real.log m →
          (#{X : Table m n | Reg a c X ∧ k ≤ m - (tab ℝ X).rank ∧ ShortRel k W X ∧ ¬ LocalRel k W X} : ℝ) ≤
            (#{X : Table m n | Reg a c X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₀ * n) := by
  obtain ⟨l, hl'⟩ : ∃ x, x = min lam 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl']; positivity
  have l1 : l ≤ 1 := by rw [hl']; exact min_le_right _ _
  have ll : l ≤ lam := by rw [hl']; exact min_le_left _ _
  obtain ⟨c₁, hc₁⟩ : ∃ x, x = η * l / 4 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨ε, hε'⟩ : ∃ x, x = c₁ / (28 * (k + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε']; positivity
  have εk : 28 * (ε * (k + 1)) = c₁ := by rw [hε']; field_simp
  obtain ⟨α₁, α10, m₁, H⟩ := one_set hη hη1 l0 l1 hε k1
  obtain ⟨-, -, -, ν₀, ν00, few⟩ := small_entropy hε
  obtain ⟨α₂, α20, m₃, S1⟩ := scale_first hε ν00 one_pos k
  obtain ⟨m₄, hl4⟩ := log_small hε
  refine ⟨c₁ / 2, by positivity, min α₁ α₂, by positivity, max (max m₁ ⌈k / ε⌉₊) (max m₃ (max m₄ 3)), ?_⟩
  intro m n W hm mn lm p p1 p2 a c ha hc W1 W2
  have m1 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have lg0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have kεn : (k : ℝ) ≤ ε * n := by
    have : (⌈k / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈k / ε⌉₊ ≤ m)
    have := (Nat.le_ceil (k / ε)).trans this
    rw [div_le_iff₀ hε] at this
    have : ε * m ≤ ε * n := by gcongr
    linarith
  have ln : Real.log m ≤ ε * n := by
    have := hl4 m (by omega)
    have : ε * m ≤ ε * n := by gcongr
    linarith
  have W2a : (W : ℝ) ≤ α₁ * m / Real.log m := W2.trans (by gcongr; exact min_le_left _ _)
  have W2b : (W : ℝ) ≤ α₂ * m / Real.log m := W2.trans (by gcongr; exact min_le_right _ _)
  obtain ⟨-, -, -, w4, -⟩ := S1 m n k k 0 m _ (by omega) mn k1 le_rfl le_rfl rfl (Nat.zero_le _) (by omega)
  have fewu : (#{s : Finset (Fin m) | #s ≤ k * W} : ℝ) ≤ Real.exp (ε * m) :=
    few m (k * W) (le_trans (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_floor W2b)) w4)
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table m n | Reg a c X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨B, hB⟩ : ∃ x, x = Tt * Real.exp (-(k * n * Real.binEntropy p) - c₁ * n + 8 * ε * (k + 1) * n) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  let G : Param m k 0 → Finset (Table m n) := fun d =>
    if #d.1 ≤ k * W ∧ (∀ b, d.2.1 b ∈ d.1) ∧ (∀ b b', d.2.2.2.2.1 b (d.2.1 b') = if b = b' then 1 else 0) ∧
      (∀ b, ∀ i ∉ d.1, d.2.2.2.2.1 b i = 0) then univ.filter (Short1 a c d.1 d.2.2.2.2.1 d.2.2.2.2.2) else ∅
  have each : ∀ d, (#(G d) : ℝ) ≤ B := by
    rintro ⟨U, P, i₀, ι, w, q⟩
    simp only [G]
    split_ifs with h
    · have := H m n W (by omega) mn (le_trans (by gcongr) lm) p p1 p2 a c ha hc W1 W2a U P w q h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [← hT, ← hc₁, ← hB] at this
      exact this
    · rw [card_empty, Nat.cast_zero]; exact B0
  have sub : ({X : Table m n | Reg a c X ∧ k ≤ m - (tab ℝ X).rank ∧ ShortRel k W X ∧ ¬ LocalRel k W X} : Finset _) ⊆
      (params m k 0 (k * W)).biUnion G := by
    intro X hX
    obtain ⟨-, reg, def', ⟨U, P, w, q, h1, h2, h3, h4, h5⟩, nl⟩ := mem_filter.1 hX
    refine mem_biUnion.2 ⟨(U, P, ⟨0, by omega⟩, ⟨Fin.elim0, fun i => i.elim0⟩, w, q), ?_, ?_⟩
    · have ws : w ∈ Short m k (k * W) := by
        refine mem_filter.2 ⟨mem_univ _, w, fun a => (card_le_card fun i hi => ?_).trans h1, fun a => Submodule.subset_span ⟨a, rfl⟩⟩
        by_contra hi'
        exact (mem_filter.1 hi).2 (h4 a i hi')
      simp only [params, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact ⟨h1, ws⟩
    · simp only [G]
      rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
      refine mem_filter.2 ⟨mem_univ _, reg, def', h5, ?_⟩
      by_contra h
      exact nl ⟨U, h1, not_lt.1 h⟩
  have pcard : (#(params m k 0 (k * W)) : ℝ) ≤ Real.exp (6 * ε * n * k) :=
    params_card hε (by omega) k1 mn (by omega) fewu kεn ln
  calc _ ≤ ∑ d ∈ params m k 0 (k * W), (#(G d) : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _d ∈ params m k 0 (k * W), B := sum_le_sum fun d _ => each d
    _ = #(params m k 0 (k * W)) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (6 * ε * n * k) * B := by gcongr
    _ = Tt * Real.exp (6 * ε * n * k + (-(k * n * Real.binEntropy p) - c₁ * n + 8 * ε * (k + 1) * n)) := by
        rw [hB, Real.exp_add (6 * ε * n * k)]; ring
    _ ≤ _ := by
        rw [← hT]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tt0
        have : 28 * (ε * (k + 1)) * n = c₁ * n := by rw [εk]
        have : 0 ≤ ε * n := by linarith
        linarith

end MarginGain
