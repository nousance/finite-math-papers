module

public import Review.MarginGainProof.Rest

@[expose] public section

/-! # The other rows, given the rows of U

One relation over O whose image lies in the span of the rows of U and the constants. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood MarginSingle
open scoped Classical

/-- Two prescribed entries. -/
lemma two_fixed {α : Type*} [Fintype α] {M : ℕ} (i₀ i₁ : Fin M) (h : i₀ ≠ i₁) (x y : α) :
    #{u : Fin M → α | u i₀ = x ∧ u i₁ = y} ≤ Fintype.card α ^ (M - 2) := by
  have : #{u : Fin M → α | u i₀ = x ∧ u i₁ = y} ≤ #(univ : Finset ({i // i ∉ ({i₀, i₁} : Finset (Fin M))} → α)) := by
    apply card_le_card_of_injOn (fun u (i : {i // i ∉ ({i₀, i₁} : Finset (Fin M))}) => u i) (fun u _ => mem_coe.2 (mem_univ _))
    intro u hu u' hu' e
    obtain ⟨-, a1, a2⟩ := mem_filter.1 (mem_coe.1 hu)
    obtain ⟨-, b1, b2⟩ := mem_filter.1 (mem_coe.1 hu')
    funext i
    by_cases hi : i ∈ ({i₀, i₁} : Finset (Fin M))
    · simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [a1, b1]
      · rw [a2, b2]
    · exact congrFun e ⟨i, hi⟩
  refine this.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_pair h]

/-- Some vector over O with an entry 0, an entry 1 and many entries of both parities has its image
in the subspace T. -/
def Mixed {M n : ℕ} (T : Submodule ℚ (Fin n → ℚ)) (Z : Fin n → Fin M → Bool) : Prop :=
  ∃ v : Fin M → OddQ, (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
    (∀ u : ZMod 2, ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ < #{i | par (v i) = u}) ∧
      (fun j => ((∑ i, if Z j i then v i else 0 : OddQ) : ℚ)) ∈ T

/-- The sum of a few rows modulo two is the reduction of a vector in T. -/
def Odd2 {M n : ℕ} (W : ℕ) (T : Submodule ℚ (Fin n → ℚ)) (Z : Fin n → Fin M → Bool) : Prop :=
  ∃ S : Finset (Fin M), S.Nonempty ∧ #S ≤ W ∧ ∃ x : Fin n → OddQ, (fun j => (x j : ℚ)) ∈ T ∧
    ∀ j, ∑ i ∈ S, (if Z j i then 1 else 0) = par (x j)

lemma reduce_red (s : ℕ) (x : OddQ) : reduce s (x : ℚ) = red s x := rfl

theorem mixed_count {η K ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hK : 0 < K) (hε : 0 < ε) :
    ∃ θ > (0 : ℝ), ∃ M₀ : ℕ, ∀ M e n : ℕ, M₀ ≤ M → M + e ≤ n → (n : ℝ) ≤ K * M →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        ∀ t : Fin n → ℕ, (∀ j, |(t j : ℝ) - p * M| ≤ θ * M) →
          ∀ T : Submodule ℚ (Fin n → ℚ), Module.finrank ℚ T ≤ e + 1 → (fun _ => 1) ∈ T →
            (#{Z : Fin n → Fin M → Bool | margins a t Z ∧ Mixed T Z} : ℝ) * MarginLower.rowWeight p n a ^ M ≤
              norma p M n * (Real.exp (ε * n) * ((M : ℝ) ^ 2 * n * (2 * Real.exp (-(η / (2 * K) * n))) + Real.exp (-n))) := by
  obtain ⟨θ, θ0, M₀, H⟩ := single_count hη hη1 hK (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) hε one_pos
  refine ⟨θ, θ0, max M₀ ⌈4 / η⌉₊, ?_⟩
  intro M e n hM hn nK p p1 p2 a ha t ht T hT oneT
  have M1 : 4 ≤ η * M := by
    have : (⌈4 / η⌉₊ : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈4 / η⌉₊ ≤ M)
    have := (Nat.le_ceil (4 / η)).trans this
    rw [div_le_iff₀ hη] at this; linarith
  have M0 : (0 : ℝ) < M := by nlinarith
  have M2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  have n0 : 0 < n := by omega
  have H0 := entropy_lower hη p1 p2
  obtain ⟨tp, htp⟩ : ∃ x, x = MarginSingle.top (1 / 4) p M := ⟨_, rfl⟩
  let 𝒞 : ∀ s, Finset (Pair M n s) := fun s =>
    {q | (s = tp → ∃ i₀ i₁, i₀ ≠ i₁ ∧ q.1 i₀ = 0 ∧ q.1 i₁ = 1) ∧ q.2 ∈ points s T ∧ ∑ j, q.2 j = a • ∑ i, q.1 i}
  have lists : ∀ s u, #{ω | (u, ω) ∈ 𝒞 s} ≤ n * (2 ^ s) ^ e := by
    intro s u
    refine (card_le_card fun ω hω => ?_).trans (points_sum n0 s e T hT oneT (a • ∑ i, u i))
    obtain ⟨-, -, h1, h2⟩ := mem_filter.1 (mem_filter.1 hω).2
    exact mem_filter.2 ⟨h1, h2⟩
  have l2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have l2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have T1 : η / 2 * M ≤ tp * Real.log 2 + Real.log 2 := by
    have := Nat.lt_floor_add_one ((1 - 1 / 4) * M * Real.binEntropy p / Real.log 2)
    rw [show ⌊(1 - 1 / 4) * M * Real.binEntropy p / Real.log 2⌋₊ = tp from htp.symm, div_lt_iff₀ (by linarith)] at this
    have : (1 - 1 / 4 : ℝ) * M * η ≤ (1 - 1 / 4) * M * Real.binEntropy p := by gcongr
    nlinarith
  have tp1 : 1 ≤ tp := by
    have : (0 : ℝ) < tp * Real.log 2 := by linarith
    have : tp ≠ 0 := by rintro rfl; simp at this
    omega
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2 ^ tp := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by rw [hG]; exact Nat.one_le_two_pow
  have last : #(𝒞 tp) ≤ M ^ 2 * (G ^ (M - 2) * (n * G ^ e)) := by
    let F : Fin M × Fin M → Finset (Fin M → ZMod (2 ^ tp)) := fun q =>
      if q.1 ≠ q.2 then univ.filter (fun u => u q.1 = 0 ∧ u q.2 = 1) else ∅
    have sub : 𝒞 tp ⊆ (((univ : Finset (Fin M × Fin M)).biUnion F).sigma (fun u => univ.filter fun ω => (u, ω) ∈ 𝒞 tp)).image fun q => (q.1, q.2) := by
      rintro ⟨u, ω⟩ hq
      obtain ⟨i₀, i₁, h, h0, h1⟩ := (mem_filter.1 hq).2.1 rfl
      refine mem_image.2 ⟨⟨u, ω⟩, mem_sigma.2 ⟨mem_biUnion.2 ⟨(i₀, i₁), mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, hq⟩⟩, rfl⟩
      simp only [F]; rw [ite_eq_left h]; exact mem_filter.2 ⟨mem_univ _, h0, h1⟩
    have cF : ∀ q, #(F q) ≤ G ^ (M - 2) := by
      intro q; simp only [F]
      split_ifs with h
      · refine (le_of_eq ?_).trans ((two_fixed q.1 q.2 h (0 : ZMod (2 ^ tp)) 1).trans (le_of_eq ?_))
        · congr!
        rw [ZMod.card, hG]
      · simp
    calc _ ≤ _ := (card_le_card sub).trans card_image_le
      _ = ∑ u ∈ (univ : Finset (Fin M × Fin M)).biUnion F, #{ω | (u, ω) ∈ 𝒞 tp} := card_sigma _ _
      _ ≤ ∑ _u ∈ (univ : Finset (Fin M × Fin M)).biUnion F, n * G ^ e := sum_le_sum fun u _ => by rw [hG]; exact lists tp u
      _ = #((univ : Finset (Fin M × Fin M)).biUnion F) * (n * G ^ e) := by rw [sum_const, smul_eq_mul]
      _ ≤ (M ^ 2 * G ^ (M - 2)) * (n * G ^ e) := by
          gcongr
          refine card_biUnion_le.trans ((sum_le_sum fun q _ => cF q).trans (le_of_eq ?_))
          rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      _ = _ := by ring
  have R := H M n (by omega) (by omega) nK p p1 p2 a ha t ht 𝒞 (fun s _ u => (lists s u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)))) (M ^ 2 * (G ^ (M - 2) * (n * G ^ e))) (by rw [← htp]; exact last)
  rw [MarginSingle.prob_count, ← htp] at R
  have sub : (#{Z : Fin n → Fin M → Bool | margins a t Z ∧ Mixed T Z} : ℝ) ≤
      #{Z : Fin n → Fin M → Bool | margins a t Z ∧ Witness tp 𝒞 fun i j => Z j i} := by
    refine Nat.cast_le.2 (card_le_card fun Z hZ => ?_)
    obtain ⟨-, mg, v, ⟨i₀, h0⟩, ⟨i₁, h1⟩, both, im⟩ := mem_filter.1 hZ
    refine mem_filter.2 ⟨mem_univ _, mg, fun i => (v i : ℚ), fun i => (v i).2, ⟨i₀, congrArg Subtype.val h0⟩, ⟨i₁, congrArg Subtype.val h1⟩, ?_, ?_⟩
    · intro u
      refine (both u).trans_le (le_of_eq ?_)
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, par_eq]
    · intro s _
      have e2 : ∀ j, (∑ i, if Z j i then (v i : ℚ) else 0) = ((∑ i, if Z j i then v i else 0 : OddQ) : ℚ) := by
        intro j; push_cast; apply sum_congr rfl; intro i _; split_ifs <;> rfl
      refine mem_filter.2 ⟨mem_univ _, fun hs => ⟨i₀, i₁, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rintro rfl; rw [h0] at h1; exact zero_ne_one h1
      · show reduce s ((v i₀ : OddQ) : ℚ) = 0
        rw [reduce_red, h0, map_zero]
      · show reduce s ((v i₁ : OddQ) : ℚ) = 1
        rw [reduce_red, h1, map_one]
      · refine mem_points.2 ⟨_, im, funext fun j => ?_⟩
        show reduce s (∑ i, if Z j i then (v i : ℚ) else 0) = _
        rw [e2, reduce_red]
      · show ∑ j, reduce s (∑ i, if Z j i then (v i : ℚ) else 0) = a • ∑ i, reduce s (v i : ℚ)
        simp only [e2, reduce_red]
        rw [← map_sum, ← map_sum, ← map_nsmul, sum_comm]
        congr 1
        rw [smul_sum]
        apply sum_congr rfl; intro i _
        rw [← mg.1 i, sum_smul]
        apply sum_congr rfl; intro j _
        cases Z j i <;> simp
  have ω0 : 0 ≤ MarginLower.rowWeight p n a ^ M := by
    have : 0 ≤ p := by linarith
    have : 0 ≤ 1 - p := by linarith
    unfold MarginLower.rowWeight; positivity
  have N0 := norma_nonneg p M n
  refine (mul_le_mul_of_nonneg_right sub ω0).trans (R.trans ?_)
  rw [mul_assoc]
  have Gr : (1 : ℝ) ≤ G := by exact_mod_cast G1
  have G0 : (0 : ℝ) < G := by linarith
  have gg : ((2 : ℝ) ^ tp) = G := by rw [hG]; push_cast; rfl
  have big : ((M ^ 2 * (G ^ (M - 2) * (n * G ^ e)) : ℕ) : ℝ) * ((2 : ℝ) ^ tp) ^ (1 - n : ℤ) ≤ (M : ℝ) ^ 2 * n * (G : ℝ)⁻¹ := by
    rw [gg]; push_cast
    have : (G : ℝ) ^ (M - 2) * G ^ e * (G : ℝ) ^ (1 - n : ℤ) ≤ (G : ℝ)⁻¹ := by
      rw [← pow_add, ← zpow_natCast, ← zpow_add₀ G0.ne', ← zpow_neg_one]
      apply zpow_le_zpow_right₀ Gr
      push_cast [Nat.cast_sub M2]; omega
    calc _ = (M : ℝ) ^ 2 * n * ((G : ℝ) ^ (M - 2) * G ^ e * (G : ℝ) ^ (1 - n : ℤ)) := by ring
      _ ≤ _ := by gcongr
  have Gi : (G : ℝ)⁻¹ ≤ 2 * Real.exp (-(η / (2 * K) * n)) := by
    have e1 : (G : ℝ) = Real.exp (tp * Real.log 2) := by
      rw [← gg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have e2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    calc (G : ℝ)⁻¹ = Real.exp (-(tp * Real.log 2)) := by rw [e1, Real.exp_neg]
      _ ≤ Real.exp (Real.log 2 + -(η / (2 * K) * n)) := by
          apply Real.exp_le_exp.2
          have : η / (2 * K) * n ≤ η / (2 * K) * (K * M) := by gcongr
          have : η / (2 * K) * (K * M) = η / 2 * M := by field_simp
          linarith
      _ = _ := by rw [Real.exp_add, ← e2]
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (big.trans (by gcongr)) le_rfl) (Real.exp_pos _).le) N0

end MarginGain
