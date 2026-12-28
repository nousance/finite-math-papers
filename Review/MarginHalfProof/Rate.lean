module

public import Review.MarginHalfProof.Counts
public import FiniteMath.Corank.Rectangle
public import Review.MarginLowerProof.Forced

@[expose] public section

/-! # The rate at half density -/

noncomputable section
namespace MarginHalf
open Finset MarginHalf.Answer
open scoped Classical

variable {n : ℕ}

theorem Answer.signs {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n u l : ℕ, n₀ ≤ n → 1 ≤ l → l < u → u ≤ n →
    (#{Y : Fin u → Fin n → Bool | (signMatrix Y).rank ≤ u - l} : ℝ) / 2 ^ (u * n) ≤
      (2 : ℝ) ^ (-(1 - ε) * n * l) := by
  obtain ⟨N, h⟩ := SignRectangle.uniform_real_signs ε hε
  refine ⟨N, fun n u l hn hl lu un => ?_⟩
  obtain ⟨-, -, h3, -⟩ := h u n l hn hl lu un
  refine le_trans (le_of_eq ?_) h3
  congr 2
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun Y => ⟨signMatrix Y.1, fun i j => ?_, Y.2⟩) ⟨?_, ?_⟩)
  · unfold signMatrix; by_cases hy : Y.1 i j = true <;> simp [hy]
  · intro Y Z e
    apply Subtype.ext
    funext i j
    have := congrFun (congrFun (congrArg Subtype.val e) i) j
    simp only [signMatrix, Matrix.of_apply] at this
    cases hy : Y.1 i j <;> cases hz : Z.1 i j <;> simp [hy, hz] at this ⊢ <;> norm_num at this
  · rintro ⟨A, h1, h2⟩
    have e : signMatrix (fun i j => decide (A i j = 1)) = A := by
      ext i j
      rcases h1 i j with h | h
      · simp [signMatrix, h]
      · simp only [signMatrix, Matrix.of_apply, h]; norm_num
    exact ⟨⟨_, by rw [e]; exact h2⟩, Subtype.ext e⟩

/-- Centering removes one dimension. -/
lemma sign_rank {u a h : ℕ} (hh : 0 < h) (ha : 0 < a) {Y : Fin u → Fin (a + a) → Bool}
    (hY : Y ∈ Sums u a fun _ => h) : (signMatrix Y).rank + 1 ≤ (mat Y).rank := by
  obtain ⟨h1, h2⟩ := mem_sums.1 hY
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row (mat Y)]
  have one := one_mem hh Y h2
  have rowm : Set.range (mat Y).row = Set.range fun i => vec (Y i) := rfl
  rw [rowm]
  apply Submodule.finrank_lt_finrank_of_lt
  have le : Submodule.span ℝ (Set.range (signMatrix Y).row) ≤ Submodule.span ℝ (Set.range fun i => vec (Y i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : (signMatrix Y).row i = (2 : ℝ) • vec (Y i) - fun _ => 1 := by
      funext j
      simp only [Matrix.row, signMatrix, Matrix.of_apply, vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : Y i j = true <;> simp [hy] <;> norm_num
    rw [this]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) one
  refine lt_of_le_of_ne le fun e => ?_
  rw [← e] at one
  let f : (Fin (a + a) → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have z : Submodule.span ℝ (Set.range (signMatrix Y).row) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have e1 : ∑ j, ((Y i j).toNat : ℝ) = a := by exact_mod_cast h1 i
    have e2 : ∀ j, (signMatrix Y).row i j = 2 * ((Y i j).toNat : ℝ) - 1 := by
      intro j; simp only [Matrix.row, signMatrix, Matrix.of_apply]
      cases Y i j <;> simp; norm_num
    simp only [f, LinearMap.sum_apply, LinearMap.proj_apply, e2]
    rw [sum_sub_distrib, ← mul_sum, e1]
    simp; ring
  have := z one
  rw [LinearMap.mem_ker] at this
  simp only [f, LinearMap.sum_apply, LinearMap.proj_apply] at this
  simp at this
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  linarith

lemma pr_mono {m a c : ℕ} {A B : (Fin m → Fin n → Bool) → Prop} (h : ∀ Y, A Y → B Y) :
    Answer.pr m n a c A ≤ Answer.pr m n a c B := by
  unfold Answer.pr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun Y hY => ?_)
  obtain ⟨u, y1, y2⟩ := mem_filter.1 hY
  exact mem_filter.2 ⟨u, y1, h Y y2⟩

lemma pr_exists {m a c : ℕ} {A : (Fin m → Fin n → Bool) → Prop} (h : 0 < Answer.pr m n a c A) :
    ∃ Y, Answer.Regular a c Y ∧ A Y := by
  by_contra hn
  push Not at hn
  apply h.ne'
  unfold Answer.pr
  rw [filter_eq_empty_iff.2 fun Y _ hY => hn Y hY.1 hY.2]
  simp

lemma pr_le_one {m a c : ℕ} (A : (Fin m → Fin n → Bool) → Prop) : Answer.pr m n a c A ≤ 1 := by
  unfold Answer.pr
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact Nat.cast_le.2 (card_le_card fun Y hY => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hY).2.1⟩)

lemma pr_le {m a c : ℕ} {A : (Fin m → Fin n → Bool) → Prop} {S : Finset (Fin m → Fin n → Bool)}
    (h : ∀ Y, Answer.Regular a c Y → A Y → Y ∈ S) :
    Answer.pr m n a c A ≤ (#S : ℝ) / #{Y : Fin m → Fin n → Bool | Answer.Regular a c Y} := by
  unfold Answer.pr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.2 (card_le_card fun Y hY => h Y (mem_filter.1 hY).2.1 (mem_filter.1 hY).2.2)

theorem Answer.half_rate {ε : ℝ} (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m n k : ℕ, Even m → Even n → m₀ ≤ m → m ≤ n →
    Real.log m ^ 2 < k → k ≤ m - 2 →
      (n.choose (n / 2) : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n (n / 2) (m / 2) (fun Y => deficiency Y = k) ∧
      pr m n (n / 2) (m / 2) (fun Y => deficiency Y = k) ≤ pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) ∧
      pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) ≤ (n.choose (n / 2) : ℝ) ^ (-((1 - ε) * k)) := by
  obtain ⟨m₁, low⟩ := MarginLower.exact_large (η := 1 / 2) (by norm_num) le_rfl hε
  obtain ⟨n₀, up⟩ := Answer.signs (half_pos hε)
  refine ⟨max (max m₁ n₀) (max 3 ⌈Real.exp (16 / ε)⌉₊), fun m n k hm hn h0 mn kl k2 => ?_⟩
  simp only [max_le_iff] at h0
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h0
  have a4 := Nat.ceil_le.1 a4
  have m1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have lm : 16 / ε ≤ Real.log m := (Real.le_log_iff_exp_le (by linarith)).2 a4
  have lm0 : 0 < Real.log m := Real.log_pos m1
  have k0 : (0 : ℝ) < k := lt_of_le_of_lt (sq_nonneg _) kl
  have k1 : 1 ≤ k := by exact_mod_cast k0
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have halfn : ((n / 2 : ℕ) : ℝ) = 1 / 2 * n := by
    obtain ⟨a, rfl⟩ := hn; rw [show (a + a) / 2 = a by omega]; push_cast; ring
  have halfm : ((m / 2 : ℕ) : ℝ) = 1 / 2 * m := by
    obtain ⟨a, rfl⟩ := hm; rw [show (a + a) / 2 = a by omega]; push_cast; ring
  have b0 : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  have b1 : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  refine ⟨?_, pr_mono fun Y h => h.ge, ?_⟩
  · refine low m n a1 mn (1 / 2) le_rfl (by norm_num) _ _ halfn halfm k (k2.trans ?_) kl.le
    have ex := Answer.half_tail (k := m - 2) hn hm mn (by omega) le_rfl
    have pos : 0 < pr m n (n / 2) (m / 2) (fun Y => m - 2 ≤ deficiency Y) := lt_of_lt_of_le (by positivity) ex
    obtain ⟨Y, y1, y2⟩ := pr_exists pos
    have : MarginLowRank.Answer.minRank m n (n / 2) (m / 2) ≤ (mat Y).rank := Nat.sInf_le ⟨Y, y1, rfl⟩
    have := (deficiency_iff Y (m - 2) (by omega)).1 y2
    omega
  · have cost := Answer.fair_cost hn hm (by omega) mn
    have cost' := cost.2.trans cost.1
    have bound := up n m (k + 1) (a2.trans mn) (by omega) (by omega) mn
    have T0 : (0 : ℝ) < F n m := by
      have : (0 : ℝ) < (F n m : ℝ) / 2 ^ (m * n) := lt_of_lt_of_le (by positivity) cost'
      by_contra h
      have h : (F n m : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h, zero_div] at this; exact lt_irrefl _ this
    have sub : ∀ Y : Fin m → Fin n → Bool, Answer.Regular (n / 2) (m / 2) Y → k ≤ deficiency Y →
        Y ∈ ({Y | (signMatrix Y).rank ≤ m - (k + 1)} : Finset (Fin m → Fin n → Bool)) := by
      intro Y y1 y2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have := (deficiency_iff Y k (by omega)).1 y2
      obtain ⟨a, rfl⟩ := hn
      rw [reg_iff, show (a + a) / 2 = a by omega] at y1
      have := sign_rank (by omega) (by omega) y1
      omega
    have main : pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) ≤
        (2 : ℝ) ^ (-(1 - ε / 2) * n * (k + 1 : ℕ)) * ((m : ℝ) + 1) ^ (2 * n) := by
      have c2 : (1 : ℝ) ≤ (F n m : ℝ) / 2 ^ (m * n) * ((m : ℝ) + 1) ^ (2 * n) := by
        have : ((m : ℝ) + 1) ^ (-(2 * n) : ℤ) = (((m : ℝ) + 1) ^ (2 * n))⁻¹ := by
          rw [zpow_neg]; norm_cast
        rw [this, inv_le_iff_one_le_mul₀ (by positivity)] at cost'
        exact cost'
      have e : pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) ≤
          (#{Y : Fin m → Fin n → Bool | (signMatrix Y).rank ≤ m - (k + 1)} : ℝ) / F n m := pr_le sub
      refine e.trans ?_
      rw [div_le_iff₀ (by positivity)] at bound
      rw [div_le_iff₀ T0]
      refine bound.trans ?_
      have p2 : (0 : ℝ) < 2 ^ (m * n) := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ p2, one_mul] at c2
      calc _ ≤ (2 : ℝ) ^ (-(1 - ε / 2) * n * (k + 1 : ℕ)) * ((F n m : ℝ) * ((m : ℝ) + 1) ^ (2 * n)) := by gcongr
        _ = _ := by ring
    by_cases big : 1 ≤ ε
    · have := pr_le_one (n := n) (a := n / 2) (c := m / 2) fun Y : Fin m → Fin n → Bool => k ≤ deficiency Y
      refine this.trans (Real.one_le_rpow b1 ?_)
      nlinarith
    · push Not at big
      refine main.trans ?_
      have l2 := Real.log_two_gt_d9
      have poly : ((m : ℝ) + 1) ^ (2 * n) ≤ (2 : ℝ) ^ (ε / 2 * n * k) := by
        have a : ((m : ℝ) + 1) ≤ Real.exp (2 * Real.log m) := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          rw [two_mul, Real.exp_add, Real.exp_log (by linarith)]; nlinarith
        have c : 4 * Real.log m ≤ ε / 2 * k * Real.log 2 := by
          rw [div_le_iff₀ hε] at lm
          have h1 : 16 * Real.log m ≤ ε * Real.log m ^ 2 := by nlinarith
          have h2 : ε * Real.log m ^ 2 ≤ ε * k := by gcongr
          have h3 : 0 < ε * k := by positivity
          nlinarith
        calc _ ≤ Real.exp (2 * Real.log m) ^ (2 * n) := by gcongr
          _ = Real.exp (n * (4 * Real.log m)) := by rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
          _ ≤ Real.exp (n * (ε / 2 * k * Real.log 2)) := by gcongr
          _ = _ := by rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
      calc _ ≤ (2 : ℝ) ^ (-(1 - ε / 2) * n * (k + 1 : ℕ)) * (2 : ℝ) ^ (ε / 2 * n * k) := by gcongr
        _ = (2 : ℝ) ^ (-(1 - ε / 2) * n * (k + 1 : ℕ) + ε / 2 * n * k) := (Real.rpow_add two_pos _ _).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (-((1 - ε) * k))) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast
            have : 0 ≤ (1 - ε / 2) * n := mul_nonneg (by linarith) n1.le
            nlinarith
        _ = ((2 : ℝ) ^ n) ^ (-((1 - ε) * k)) := by rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
        _ ≤ _ := by
            apply Real.rpow_le_rpow_of_nonpos b0 (choose_le_two _ _)
            have : 0 ≤ (1 - ε) * k := mul_nonneg (by linarith) k0.le
            linarith

end MarginHalf
