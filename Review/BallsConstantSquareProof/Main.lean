module

public import Review.BallsConstantSquareProof.Pair

@[expose] public section

/-! Constant squares in a uniform table with fixed margins. -/

noncomputable section
namespace BallsSq
open Finset
open scoped Classical

variable {m n : ℕ}

lemma tangent (a : ℝ) (Q : ℕ) : (2 : ℝ) ^ a * (1 + (Q - a) * Real.log 2) ≤ 2 ^ Q := by
  have h : (2 : ℝ) ^ Q = 2 ^ a * 2 ^ ((Q : ℝ) - a) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num)]
  have := Real.add_one_le_exp (Real.log 2 * ((Q : ℝ) - a))
  linarith

lemma step {r : Fin m → ℕ} {c : Fin n → ℕ} {Δ : ℕ} (hΔ : ∀ i j, r i ≤ r j + Δ) {η : ℝ} (hη : 0 ≤ η)
    (h0 : ∀ j, η * m ≤ c j) (h1 : ∀ j, (c j : ℝ) ≤ (1 - η) * m)
    {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I) (J : Finset (Fin n)) (b : Bool) :
    (#(good r c (insert i I) J b) : ℝ) * 2 ^ (η * #J) ≤ 2 ^ Δ * #(good r c I J b) := by
  obtain ⟨a, ha⟩ : ∃ a, a = η * #J := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = univ \ insert i I := ⟨_, rfl⟩
  have hRm : (#R : ℝ) ≤ m := by
    have : #R ≤ m := (card_le_univ R).trans (by simp)
    exact_mod_cast this
  -- many disagreements
  have many : ∀ X ∈ good r c (insert i I) J b, a * m ≤ ∑ j ∈ R, (#{y ∈ J | X i y ≠ X j y} : ℝ) := by
    intro X hX
    have hX1 := mem_filter.1 hX
    have hX2 := mem_filter.1 hX1.1
    have e1 : ∑ j ∈ R, #{y ∈ J | X i y ≠ X j y} = ∑ y ∈ J, #{j | X j y ≠ b} := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have : ∀ j ∈ univ \ R, (if X j y ≠ b then 1 else 0) = 0 := by
        intro j hj
        have : j ∈ insert i I := by rw [hR] at hj; simpa using hj
        rw [ite_eq_right]; exact not_not.2 (hX1.2 j this y hy)
      rw [← sum_sdiff (subset_univ R), sum_eq_zero this, zero_add]
      refine sum_congr rfl fun j _ => ?_
      rw [hX1.2 i (mem_insert_self _ _) y hy]
      simp [eq_comm]
    have e2 : ∀ y ∈ J, η * m ≤ (#{j | X j y ≠ b} : ℝ) := by
      intro y _
      have hc := hX2.2.2 y
      have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => X j y = true)
      rw [hc, card_univ, Fintype.card_fin] at hh
      have hh2 : (c y : ℝ) + #{j | ¬ X j y = true} = m := by exact_mod_cast hh
      cases b
      · have : #{j | X j y ≠ false} = c y := by rw [← hc]; congr 1; ext j; simp
        rw [this]; exact h0 y
      · have := h1 y
        change η * m ≤ (#{j | ¬ X j y = true} : ℝ)
        linarith
    have e3 : (∑ j ∈ R, (#{y ∈ J | X i y ≠ X j y} : ℝ)) = ∑ y ∈ J, (#{j | X j y ≠ b} : ℝ) := by exact_mod_cast e1
    rw [e3]
    have := card_nsmul_le_sum J _ _ e2
    rw [nsmul_eq_mul] at this
    rw [ha]; linarith
  rw [← ha]
  have hsub : #(good r c (insert i I) J b) ≤ #(good r c I J b) := by
    refine card_le_card fun X hX => ?_
    have := mem_filter.1 hX
    exact mem_filter.2 ⟨this.1, fun k hk => this.2 k (mem_insert_of_mem hk)⟩
  have hp : (1 : ℝ) ≤ 2 ^ Δ := one_le_pow₀ (by norm_num)
  by_cases hA : (good r c (insert i I) J b) = ∅
  · rw [hA]; simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast i.pos
  rcases R.eq_empty_or_nonempty with hR0 | hR0
  · obtain ⟨X, hX⟩ := ne_empty_iff_nonempty.1 hA
    have := many X hX
    rw [hR0, sum_empty] at this
    have : a = 0 := le_antisymm (by by_contra h; push Not at h; nlinarith) ha0
    rw [this, Real.rpow_zero, mul_one]
    have hsub' : (#(good r c (insert i I) J b) : ℝ) ≤ #(good r c I J b) := by exact_mod_cast hsub
    nlinarith [Nat.cast_nonneg (α := ℝ) #(good r c I J b)]
  have hRpos : (0 : ℝ) < #R := by exact_mod_cast card_pos.2 hR0
  have lower : ∀ X ∈ good r c (insert i I) J b, #R * (2 : ℝ) ^ a ≤ ∑ j ∈ R, (2 : ℝ) ^ #{y ∈ J | X i y ≠ X j y} := by
    intro X hX
    have h2 := sum_le_sum fun j (_ : j ∈ R) => tangent a #{y ∈ J | X i y ≠ X j y}
    refine le_trans ?_ h2
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have h3 := many X hX
    have h4 : 0 ≤ (∑ j ∈ R, (#{y ∈ J | X i y ≠ X j y} : ℝ) - #R * a) * Real.log 2 := by
      refine mul_nonneg ?_ (Real.log_nonneg (by norm_num))
      nlinarith
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) a]
  have upper : ∀ j ∈ R, ∑ X ∈ good r c (insert i I) J b, (2 : ℝ) ^ #{y ∈ J | X i y ≠ X j y} ≤ 2 ^ Δ * #(good r c I J b) := by
    intro j hj
    have hj2 : j ∉ insert i I := by rw [hR] at hj; exact (mem_sdiff.1 hj).2
    have := pair (c := c) hΔ (i := i) (j := j) (fun h => hj2 (h ▸ mem_insert_self _ _)) hi (fun h => hj2 (mem_insert_of_mem h)) J b
    exact_mod_cast this
  have h5 := (sum_le_sum lower).trans ((sum_comm).le.trans (sum_le_sum upper))
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h5
  refine le_of_mul_le_mul_left ?_ hRpos
  linarith

lemma many_rows {r : Fin m → ℕ} {c : Fin n → ℕ} {Δ : ℕ} (hΔ : ∀ i j, r i ≤ r j + Δ) {η : ℝ} (hη : 0 ≤ η)
    (h0 : ∀ j, η * m ≤ c j) (h1 : ∀ j, (c j : ℝ) ≤ (1 - η) * m)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (b : Bool) :
    (#(good r c I J b) : ℝ) * 2 ^ (#I * (η * #J)) ≤ 2 ^ (#I * Δ) * #(tables r c) := by
  induction I using Finset.induction_on with
  | empty => simp; exact_mod_cast card_filter_le _ _
  | insert i I hi ih =>
    have h := step hΔ hη h0 h1 hi J b
    rw [card_insert_of_notMem hi]
    have e : (2 : ℝ) ^ (((#I + 1 : ℕ) : ℝ) * (η * #J)) = 2 ^ (#I * (η * #J)) * 2 ^ (η * #J) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [e, add_mul, one_mul, pow_add]
    have p := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (#I * (η * #J))
    calc _ = (#(good r c (insert i I) J b) * 2 ^ (η * #J)) * (2 : ℝ) ^ (#I * (η * #J)) := by ring
      _ ≤ (2 ^ Δ * #(good r c I J b)) * 2 ^ (#I * (η * #J)) := mul_le_mul_of_nonneg_right h p.le
      _ = 2 ^ Δ * (#(good r c I J b) * 2 ^ (#I * (η * #J))) := by ring
      _ ≤ 2 ^ Δ * (2 ^ (#I * Δ) * #(tables r c)) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- X has a constant submatrix with u rows and u columns. -/
def Constant (u : ℕ) (X : Table m n) : Prop :=
  ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (b : Bool), #I = u ∧ #J = u ∧ ∀ i ∈ I, ∀ j ∈ J, X i j = b

/-- The least positive k for which no k by k submatrix is constant. -/
def least (X : Table m n) : ℕ := sInf {k | 1 ≤ k ∧ ¬ Constant k X}

lemma Constant.mono {u v : ℕ} (h : v ≤ u) {X : Table m n} (hX : Constant u X) : Constant v X := by
  obtain ⟨I, J, b, hI, hJ, hb⟩ := hX
  obtain ⟨I', h1, h2⟩ := exists_subset_card_eq (hI ▸ h)
  obtain ⟨J', h3, h4⟩ := exists_subset_card_eq (hJ ▸ h)
  exact ⟨I', J', b, h2, h4, fun i hi j hj => hb i (h1 hi) j (h3 hj)⟩

lemma not_constant (X : Table m n) : ¬ Constant (m + 1) X := by
  rintro ⟨I, J, b, hI, -, -⟩
  have := card_le_univ I
  simp at this; omega

lemma least_spec (X : Table m n) : 1 ≤ least X ∧ ¬ Constant (least X) X :=
  Nat.sInf_mem (s := {k | 1 ≤ k ∧ ¬ Constant k X}) ⟨m + 1, by omega, not_constant X⟩

lemma least_le (X : Table m n) : least X ≤ m + 1 := Nat.sInf_le ⟨by omega, not_constant X⟩

lemma least_gt {u : ℕ} (hu : 1 ≤ u) {X : Table m n} : u < least X ↔ Constant u X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h2; exact absurd (Nat.sInf_le (s := {k | 1 ≤ k ∧ ¬ Constant k X}) ⟨hu, h2⟩) (not_le.2 h)
  · by_contra h2; push Not at h2; exact (least_spec X).2 (h.mono h2)

def pr (r : Fin m → ℕ) (c : Fin n → ℕ) (E : Table m n → Prop) : ℝ := (#{X ∈ tables r c | E X} : ℝ) / #(tables r c)

theorem square {r : Fin m → ℕ} {c : Fin n → ℕ} {Δ : ℕ} (hΔ : ∀ i j, r i ≤ r j + Δ) {η : ℝ} (hη : 0 ≤ η)
    (h0 : ∀ j, η * m ≤ c j) (h1 : ∀ j, (c j : ℝ) ≤ (1 - η) * m) (hT : (tables r c).Nonempty) (u : ℕ) :
    pr r c (fun X => u < least X) ≤ 2 * m.choose u * n.choose u * 2 ^ ((u : ℝ) * Δ - η * u ^ 2) := by
  have hT' : (0 : ℝ) < #(tables r c) := by exact_mod_cast card_pos.2 hT
  unfold pr
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · have h : (#((tables r c).filter fun X => 0 < least X) : ℝ) ≤ #(tables r c) := by exact_mod_cast card_filter_le _ _
    have h2 := div_le_one_of_le₀ h hT'.le
    simp only [Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one]
    norm_num
    refine le_trans (le_of_eq ?_) (h2.trans one_le_two)
    congr!
  rw [div_le_iff₀ hT']
  have hs : (tables r c).filter (fun X => u < least X) ⊆
      ((powersetCard u (univ : Finset (Fin m)) ×ˢ powersetCard u (univ : Finset (Fin n))) ×ˢ (univ : Finset Bool)).biUnion
        fun p => good r c p.1.1 p.1.2 p.2 := by
    intro X hX
    have hX := mem_filter.1 hX
    obtain ⟨I, J, b, hI, hJ, hb⟩ := (least_gt hu).1 hX.2
    refine mem_biUnion.2 ⟨((I, J), b), ?_, mem_filter.2 ⟨hX.1, hb⟩⟩
    simp [mem_powersetCard, hI, hJ]
  have h2 := (card_le_card hs).trans card_biUnion_le
  have h3 : (#((tables r c).filter fun X => u < least X) : ℝ) ≤
      ∑ p ∈ (powersetCard u (univ : Finset (Fin m)) ×ˢ powersetCard u (univ : Finset (Fin n))) ×ˢ (univ : Finset Bool),
        (#(good r c p.1.1 p.1.2 p.2) : ℝ) := by exact_mod_cast h2
  refine le_trans (le_of_eq ?_) (h3.trans ?_)
  · congr!
  have h4 : ∀ p ∈ (powersetCard u (univ : Finset (Fin m)) ×ˢ powersetCard u (univ : Finset (Fin n))) ×ˢ (univ : Finset Bool),
      (#(good r c p.1.1 p.1.2 p.2) : ℝ) ≤ 2 ^ ((u : ℝ) * Δ - η * u ^ 2) * #(tables r c) := by
    intro p hp
    have hp := mem_product.1 (mem_product.1 hp).1
    have hI := (mem_powersetCard.1 hp.1).2
    have hJ := (mem_powersetCard.1 hp.2).2
    have := many_rows hΔ hη h0 h1 p.1.1 p.1.2 p.2
    rw [hI, hJ] at this
    have p0 := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (u * (η * u))
    rw [Real.rpow_sub (by norm_num), div_mul_eq_mul_div, show η * (u : ℝ) ^ 2 = u * (η * u) by ring, le_div_iff₀ p0]
    refine this.trans (le_of_eq ?_)
    rw [show (u : ℝ) * Δ = ((u * Δ : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine (sum_le_sum h4).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  simp only [card_product, card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_bool]
  push_cast; ring

end BallsSq
