module

public import Review.MarginGoodProof.Array
public import Review.MarginLowerProof.Repeat

@[expose] public section

/-! # Pieces of the union bound of Section 5

Counting form of the estimate for one system on the remaining rows, the number of
constants d, and the rows determined by the short relations. -/

noncomputable section
namespace MarginSystem
open MarginGood Finset MarginCost
open scoped Classical

lemma row_bits {n : ℕ} (p : ℝ) (x : Fin n → Bool) :
    ∏ j, (if x j then p else 1 - p) = MarginLower.rowWeight p n (∑ j, (x j).toNat) := by
  unfold MarginLower.rowWeight
  have h : n - ∑ j, (x j).toNat = ∑ j, (1 - (x j).toNat) := by
    have : ∑ j, (1 - (x j).toNat) + ∑ j, (x j).toNat = n := by
      rw [← sum_add_distrib, sum_congr rfl fun j _ => Nat.sub_add_cancel (Bool.toNat_le (x j))]; simp
    omega
  rw [h, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  cases x j <;> simp

/-- Tables on the remaining rows that satisfy one system, counted by their common weight. -/
lemma rest_weight {M n r a : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (Fin M → Bool) → Prop) (v : Fin M → Grp t)
    (ω : Fin n → Grp t) (col : Fin n → ℕ) :
    (#{Z : Fin n → Fin M → Bool | ((∀ i, ∑ j, (Z j i).toNat = a) ∧ ∀ j, ∑ i, (Z j i).toNat = col j) ∧
        ∀ j, E (Z j) ∧ pick v (Z j) = ω j} : ℝ) * MarginLower.rowWeight p n a ^ M =
      restricted (fun j => law p E v (ω j)) (fun _ => a) col := by
  unfold restricted
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro Z _
  by_cases h1 : (∀ i, ∑ j, (Z j i).toNat = a) ∧ ∀ j, ∑ i, (Z j i).toNat = col j
  · by_cases h2 : ∀ j, E (Z j) ∧ pick v (Z j) = ω j
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]
      have : ∀ j, law p E v (ω j) (Z j) = ∏ i, (if Z j i then p else 1 - p) := fun j => ite_eq_left (h2 j)
      simp only [this]
      rw [prod_comm]
      simp only [row_bits p fun j => Z j _, h1.1, prod_const, card_univ, Fintype.card_fin]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_left h1]
      push Not at h2
      obtain ⟨j, hj⟩ := h2
      symm
      apply prod_eq_zero (mem_univ j)
      exact ite_eq_right fun h => hj h.1 h.2
  · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1]

/-- The estimate for one system in counting form. -/
theorem rest_count {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (r : ℕ) (t : Fin r → ℕ) (v : Fin M → Grp t) (I : Finset (Fin M)) (S : ℝ)
        (E : (Fin M → Bool) → Prop), 11 / η * Real.log M ≤ S → Separated I S v →
        Good p E ((M : ℝ) ^ 10)⁻¹ v → ∀ (ω : Fin n → Grp t) (a : ℕ) (col : Fin n → ℕ),
          (Fintype.card (Grp t) : ℝ) ^ n *
            (#{Z : Fin n → Fin M → Bool | ((∀ i, ∑ j, (Z j i).toNat = a) ∧ ∀ j, ∑ i, (Z j i).toNat = col j) ∧
              ∀ j, E (Z j) ∧ pick v (Z j) = ω j} * MarginLower.rowWeight p n a ^ M) ≤
            Fintype.card (Grp t) * (Real.exp (ε * n) * norma p M n) := by
  obtain ⟨M₀, h⟩ := system hη hε
  refine ⟨M₀, fun M n hM hn p p1 p2 r t v I S E hS sep good ω a col => ?_⟩
  rw [rest_weight]
  exact h M n hM hn p p1 p2 r t v I S E hS sep good ω (fun _ => a) col

/-- The constants of the equations: a multiple of d by n fixes d up to n^r choices. -/
lemma few_constants {n r : ℕ} (hn : 0 < n) (t : Fin r → ℕ) (x : Grp t) : #{d : Grp t | n • d = x} ≤ n ^ r := by
  have one : ∀ (s : ℕ) (y : ZMod (2 ^ s)), #{d : ZMod (2 ^ s) | n • d = y} ≤ n := by
    intro s y
    have : NeZero (2 ^ s) := ⟨by positivity⟩
    -- values of d in the integers, multiplied by n, lie in one class below n times the modulus
    have hy := y.val_lt
    calc _ ≤ #(range n) := by
          apply card_le_card_of_injOn (fun d => n * d.val / 2 ^ s)
          · intro d _
            simp only [coe_range, Set.mem_Iio]
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            exact Nat.mul_lt_mul_of_pos_left d.val_lt hn
          · intro d hd d' hd' e
            have cls : ∀ d : ZMod (2 ^ s), n • d = y → n * d.val % 2 ^ s = y.val := by
              intro d h
              rw [← h, ← ZMod.val_natCast]
              congr 1
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]
            have h1 := cls d (mem_filter.1 (mem_coe.1 hd)).2
            have h2 := cls d' (mem_filter.1 (mem_coe.1 hd')).2
            have h3 := Nat.div_add_mod (n * d.val) (2 ^ s)
            have h4 := Nat.div_add_mod (n * d'.val) (2 ^ s)
            dsimp only at e
            rw [h1, e] at h3
            rw [h2] at h4
            exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hn (h3.symm.trans h4))
      _ = n := card_range n
  have sub : ({d : Grp t | n • d = x} : Finset (Grp t)) ⊆ Fintype.piFinset fun l => {d | n • d = x l} := by
    intro d hd
    rw [Fintype.mem_piFinset]
    intro l
    exact mem_filter.2 ⟨mem_univ _, congrFun (mem_filter.1 hd).2 l⟩
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  calc _ ≤ ∏ _l : Fin r, n := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun l _ => one _ _
    _ = _ := by simp

/-- The pivot rows are determined by the others and the constants of the short relations. -/
lemma pivots_determined {m n k₁ : ℕ} (P : Fin k₁ ↪ Fin m) (w : Fin k₁ → Fin m → ZMod 2)
    (hw : ∀ a b, w a (P b) = if a = b then 1 else 0) (q : Fin k₁ → ZMod 2) {X X' : Fin m → Fin n → Bool}
    (h : ∀ a j, ∑ i, (if X i j then w a i else 0) = q a) (h' : ∀ a j, ∑ i, (if X' i j then w a i else 0) = q a)
    (same : ∀ i, (∀ a, i ≠ P a) → X i = X' i) : X = X' := by
  funext i j
  by_cases hi : ∃ a, i = P a
  · obtain ⟨a, rfl⟩ := hi
    have e := (h a j).trans (h' a j).symm
    rw [← add_sum_erase _ _ (mem_univ (P a)), ← add_sum_erase (a := P a) univ
      (fun i => if X' i j then w a i else 0) (mem_univ _)] at e
    have rest : ∑ x ∈ univ.erase (P a), (if X x j then w a x else 0) =
        ∑ x ∈ univ.erase (P a), (if X' x j then w a x else 0) := by
      apply sum_congr rfl
      intro x hx
      by_cases hb : ∃ b, x = P b
      · obtain ⟨b, rfl⟩ := hb
        have : a ≠ b := by rintro rfl; exact (ne_of_mem_erase hx) rfl
        rw [hw, ite_eq_right this]; simp
      · push Not at hb
        rw [same x hb]
    rw [rest, add_left_inj, hw, ite_eq_left rfl] at e
    cases hx : X (P a) j <;> cases hx' : X' (P a) j <;> simp [hx, hx'] at e ⊢
  · push Not at hi
    rw [same i hi]

end MarginSystem
