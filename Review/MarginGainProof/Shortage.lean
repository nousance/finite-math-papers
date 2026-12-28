module

public import Review.MarginGainProof.OneUse
public import Review.MarginGainProof.Gain

@[expose] public section

/-! # A shortage of local relations

Lemma 14.2, second step: k independent parity relations on a small set U without k independent
rational relations on U cost an extra exponential factor. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood MarginSingle
open scoped Classical

/-- Sums of few rows modulo two in a given subspace. -/
theorem odd2_count {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M W e n : ℕ, M₀ + W ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (a : ℕ) (t : Fin n → ℕ) (T : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ T ≤ e →
        ∀ (F Y : ℝ), (#{S : Finset (Fin M) | #S ≤ W} : ℝ) ≤ F →
          (∀ f ≤ W, Real.exp (n * (f / (M - f : ℕ) : ℝ)) * (n : ℝ) ^ f ≤ Y) →
            (#{Z : Fin n → Fin M → Bool | margins a t Z ∧ Odd2 W T Z} : ℝ) * MarginLower.rowWeight p n a ^ M ≤
              norma p M n * (F * (2 ^ e * (MarginLower.rowWeight p n a * (Real.exp (ε * n) * Y)))) := by
  obtain ⟨M₀, H⟩ := parity_row hη hε
  refine ⟨M₀, ?_⟩
  intro M W e n hM hn p p1 p2 a t T hT F Y hF hY
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  have N0 := norma_nonneg p M n
  have Y0 : 0 ≤ Y := le_trans (by positivity) (hY 0 (Nat.zero_le _))
  let cst : (Fin n → ZMod (2 ^ 1)) → Fin n → ZMod 2 := fun ω j => ZMod.castHom (by norm_num : 2 ∣ 2 ^ 1) (ZMod 2) (ω j)
  let G : Finset (Fin M) × (Fin n → ZMod (2 ^ 1)) → Finset (Fin n → Fin M → Bool) := fun q =>
    if q.1.Nonempty then univ.filter (fun Z => margins a t Z ∧ ∀ j, ∑ i ∈ q.1, (if Z j i then 1 else 0) = cst q.2 j) else ∅
  have sub : ({Z : Fin n → Fin M → Bool | margins a t Z ∧ Odd2 W T Z} : Finset _) ⊆
      (({S : Finset (Fin M) | #S ≤ W} : Finset _) ×ˢ points 1 T).biUnion G := by
    intro Z hZ
    obtain ⟨-, mg, S, ne, cS, x, xT, hx⟩ := mem_filter.1 hZ
    refine mem_biUnion.2 ⟨(S, fun j => red 1 (x j)), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, cS⟩, mem_points.2 ⟨x, xT, rfl⟩⟩, ?_⟩
    simp only [G]; rw [ite_eq_left ne]
    exact mem_filter.2 ⟨mem_univ _, mg, hx⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ω * (Real.exp (ε * n) * Y) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have each : ∀ q ∈ (({S : Finset (Fin M) | #S ≤ W} : Finset _) ×ˢ points 1 T), (#(G q) : ℝ) * ω ^ M ≤ norma p M n * E := by
    rintro ⟨S, τ⟩ hq
    have cS := (mem_filter.1 (mem_product.1 hq).1).2
    simp only [G]
    split_ifs with ne
    · have := H M (M - #S) #S n (by dsimp only at cS; omega) (by dsimp only at cS; omega) hn p p1 p2 a t S rfl ne (cst τ)
      rw [← hω] at this
      refine this.trans ?_
      rw [hE]
      have := hY #S cS
      gcongr
    · rw [card_empty, Nat.cast_zero, zero_mul]; positivity
  have cp : (#(points 1 T) : ℝ) ≤ 2 ^ e := by
    have := points_card 1 e T hT
    exact_mod_cast this
  rw [← hω, ← hE]
  calc _ ≤ (∑ q ∈ ({S : Finset (Fin M) | #S ≤ W} : Finset _) ×ˢ points 1 T, (#(G q) : ℝ)) * ω ^ M := by
        gcongr; exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ = ∑ q ∈ ({S : Finset (Fin M) | #S ≤ W} : Finset _) ×ˢ points 1 T, (#(G q) : ℝ) * ω ^ M := sum_mul _ _ _
    _ ≤ ∑ _q ∈ ({S : Finset (Fin M) | #S ≤ W} : Finset _) ×ˢ points 1 T, norma p M n * E := sum_le_sum each
    _ = (#{S : Finset (Fin M) | #S ≤ W} * #(points 1 T) : ℝ) * (norma p M n * E) := by
        rw [sum_const, nsmul_eq_mul, card_product]; push_cast; rfl
    _ ≤ (F * 2 ^ e) * (norma p M n * E) := by
        have : (0 : ℝ) ≤ F := le_trans (Nat.cast_nonneg _) hF
        gcongr
    _ = _ := by ring

/-- One of the two cases occurs. -/
theorem dichotomy {m n k a c M W : ℕ} (hn : 0 < n) (hc : 0 < c) (X : Table m n) (reg : Reg a c X)
    (hk : k ≤ m) (hr : (tab ℝ X).rank ≤ m - k) (U : Finset (Fin m)) (σ : Fin M ≃ {i // i ∉ U}) (M0 : 0 < M)
    (hW : ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ W) (few : Module.finrank ℚ (rel (inner U X)) < k) :
    Mixed (rows (inner U X)) (outer σ X) ∨ Odd2 W (rows (inner U X)) (outer σ X) := by
  have col : ∀ j, #{i | X i j = true} = c := ((Answer.reg_same a c X).2 reg).2
  obtain ⟨v, ⟨i₀, h0⟩, ⟨i₁, h1⟩, im⟩ := outside hn hc X col hk hr U σ M0 few
  have c01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  -- the sum over the rows with a prescribed parity
  have par1 : ∀ j, ∑ i ∈ univ.filter (fun i => par (v i) = 1), (if outer σ X j i then (1 : ZMod 2) else 0) =
      par (∑ i, if outer σ X j i then v i else 0) := by
    intro j
    rw [map_sum, sum_filter]
    apply sum_congr rfl; intro i _
    rcases c01 (par (v i)) with h | h <;> by_cases hx : outer σ X j i = true <;> simp [h, hx]
  by_cases big : ∀ u : ZMod 2, ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ < #{i | par (v i) = u}
  · exact Or.inl ⟨v, ⟨i₀, h0⟩, ⟨i₁, h1⟩, big, im⟩
  right
  push Not at big
  obtain ⟨u, hu⟩ := big
  rcases c01 u with rfl | rfl
  · refine ⟨_, ⟨i₀, mem_filter.2 ⟨mem_univ _, by rw [h0, map_zero]⟩⟩, hu.trans hW,
      fun j => ((c : OddQ) - ∑ i, if inner U X i j then 1 else 0) + ∑ i, (if outer σ X j i then v i else 0), ?_, ?_⟩
    · have e : (fun j => ((((c : OddQ) - ∑ i, if inner U X i j then 1 else 0) + ∑ i, (if outer σ X j i then v i else 0) : OddQ) : ℚ)) =
          ((c : ℚ) • (fun _ => (1 : ℚ)) - fun j => ∑ i, if inner U X i j then ((fun _ => 1 : {i // i ∈ U} → ℚ) i) else 0) +
            fun j => ((∑ i, (if outer σ X j i then v i else 0) : OddQ) : ℚ) := by
        funext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        push_cast
        congr 2
        apply sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [e]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_rows _)) (comb_rows _ _)) im
    · intro j
      rw [map_add, ← par1, map_sub, map_natCast, ← reg.2 j, split_sum U σ]
      have e1 : (∑ i ∈ univ.filter (fun i => par (v i) = 0), (if outer σ X j i then (1 : ZMod 2) else 0)) +
          ∑ i ∈ univ.filter (fun i => par (v i) = 1), (if outer σ X j i then (1 : ZMod 2) else 0) =
            ∑ i, (if outer σ X j i then (1 : ZMod 2) else 0) := by
        rw [sum_filter, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl; intro i _
        rcases c01 (par (v i)) with h | h <;> simp [h]
      have two : ∀ x : ZMod 2, x + x = 0 := by decide
      have e2 : par (∑ i : {i // i ∈ U}, if inner U X i j then 1 else 0) = ((∑ i : {i // i ∈ U}, (X i j).toNat : ℕ) : ZMod 2) := by
        rw [map_sum]; push_cast; apply sum_congr rfl; intro i _
        cases h : X i j <;> simp [inner, h]
      have e3 : ∑ i, (if outer σ X j i then (1 : ZMod 2) else 0) = ((∑ i, (X (σ i) j).toNat : ℕ) : ZMod 2) := by
        push_cast; apply sum_congr rfl; intro i _
        cases h : X (σ i) j <;> simp [outer, h]
      rw [e2, Nat.cast_add, add_sub_cancel_left, ← e3, ← e1, add_assoc, two, add_zero]
  · refine ⟨_, ⟨i₁, mem_filter.2 ⟨mem_univ _, by rw [h1, map_one]⟩⟩, hu.trans hW, _, im, par1⟩

end MarginGain
