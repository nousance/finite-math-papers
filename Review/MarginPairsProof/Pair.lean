module

public import Review.MarginPairsProof.Few
public import Review.MarginLowerProof.Repeat

@[expose] public section

/-! # Two linked rows, and an upper bound for any event about a few rows -/

noncomputable section
namespace MarginPairs
open Finset MarginLowRank.Answer
open scoped Real Classical

/-- Splitting an event by the values of a few rows. -/
lemma pr_split {m n a c s : ℕ} (ρ : Fin s ↪ Fin m) (P : (Fin s → Fin n → Bool) → Prop) :
    pr m n a c (fun X => P fun i => X (ρ i)) =
      ∑ x : Fin s → Fin n → Bool with (∀ i, #{j | x i j = true} = a) ∧ P x,
        pr m n a c (fun X => ∀ i, X (ρ i) = x i) := by
  unfold pr
  rw [← sum_div, ← Nat.cast_sum]
  congr 2
  rw [card_eq_sum_card_fiberwise (f := fun X : Fin m → Fin n → Bool => fun i => X (ρ i))
    (t := {x : Fin s → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧ P x})]
  · apply sum_congr rfl
    intro x hx
    congr 1
    ext X
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun i => congrFun h3 i⟩
    · rintro ⟨h1, h2⟩
      have : (fun i => X (ρ i)) = x := funext h2
      exact ⟨⟨h1, by rw [this]; exact hx.2⟩, this⟩
  · intro X hX
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hX ⊢
    exact ⟨fun i => hX.1.1 _, hX.2⟩

/-- The probability of an event about s given rows is at most a constant times its
probability for independent uniform rows of weight a. -/
theorem few_upper (cgm : DenseEnumeration) (s : ℕ) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (ρ : Fin s ↪ Fin m) (P : (Fin s → Fin n → Bool) → Prop),
          pr m n a c (fun X => P fun i => X (ρ i)) ≤
            C * #{x : Fin s → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧ P x} /
              (n.choose a : ℝ) ^ s := by
  obtain ⟨n₀, h0⟩ := few_log cgm s hl hη one_pos
  refine ⟨Real.exp (s / (2 * lam) + 1), Real.exp_pos _, max n₀ 1, ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc ρ P
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  rw [pr_split]
  have each : ∀ x ∈ ({x : Fin s → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧ P x} : Finset _),
      pr m n a c (fun X => ∀ i, X (ρ i) = x i) ≤
        Real.exp (s / (2 * lam) + 1) / (n.choose a : ℝ) ^ s := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨b0, h1, h2⟩ := h0 m n (by omega) hm hmn p p1 p2 a c ha hc ρ x hx.1
    rw [le_div_iff₀ (by positivity), mul_comm]
    rw [← Real.log_le_iff_le_exp (by positivity)]
    have t : tilt p m x ≤ s / (2 * lam) := by
      unfold tilt
      have : 0 ≤ (p * (1 - p))⁻¹ * ∑ j, dev p (fun i => x i j) ^ 2 := by positivity
      calc _ ≤ 1 / (2 * m) * (n * s : ℝ) := by gcongr; linarith
        _ = s * (n / m) / 2 := by field_simp
        _ ≤ s * (1 / lam) / 2 := by
            have h : (n : ℝ) / m ≤ 1 / lam := by rw [div_le_div_iff₀ m0 hl]; linarith
            have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
            linarith
        _ = _ := by field_simp
    linarith [(abs_le.1 h2).2]
  refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

/-- If the second row is a function of the first and the exponent is constant, the pair has
probability close to exp τ / b. -/
theorem pair_near (cgm : DenseEnumeration) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ i i' : Fin m, i ≠ i' →
        ∀ (f : (Fin n → Bool) → Fin n → Bool) (τ : ℝ),
          (∀ x, #{j | x j = true} = a → #{j | f x j = true} = a ∧ tilt p m ![x, f x] = τ) →
            0 < pr m n a c (fun X => X i' = f (X i)) ∧
            |Real.log (pr m n a c (fun X => X i' = f (X i))) -
              Real.log (Real.exp τ / n.choose a)| ≤ δ := by
  obtain ⟨n₀, h0⟩ := few_log cgm 2 hl hη hδ
  refine ⟨n₀, ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc i i' hi f τ hf
  let ρ : Fin 2 ↪ Fin m := ⟨![i, i'], by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [Ne.symm]⟩
  have sp : pr m n a c (fun X => X i' = f (X i)) =
      ∑ x : Fin n → Bool with #{j | x j = true} = a,
        pr m n a c (fun X => ∀ k, X (ρ k) = ![x, f x] k) := by
    refine (pr_split ρ (fun y : Fin 2 → Fin n → Bool => y 1 = f (y 0))).trans ?_
    refine sum_bij' (fun y _ => y 0) (fun x _ => ![x, f x]) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy.1 0
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨fun k => ?_, rfl⟩
      fin_cases k
      · exact hx
      · exact (hf x hx).1
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      funext k
      fin_cases k
      · rfl
      · exact hy.2.symm
    · intro x _; rfl
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have : ![y 0, f (y 0)] = y := by
        funext k
        fin_cases k
        · rfl
        · exact hy.2.symm
      rw [this]
  have cnt : #{x : Fin n → Bool | #{j | x j = true} = a} = n.choose a := by
    rw [← MarginLowRank.card_rows n a]
    congr 1; ext x; simp [ones]
  have hx : ∀ x : Fin n → Bool, #{j | x j = true} = a → 0 < (n.choose a : ℝ) ∧
      Real.exp (τ - δ) / (n.choose a : ℝ) ^ 2 ≤ pr m n a c (fun X => ∀ k, X (ρ k) = ![x, f x] k) ∧
      pr m n a c (fun X => ∀ k, X (ρ k) = ![x, f x] k) ≤ Real.exp (τ + δ) / (n.choose a : ℝ) ^ 2 := by
    intro x hx
    obtain ⟨b0, h1, h2⟩ := h0 m n hn hm hmn p p1 p2 a c ha hc ρ ![x, f x] (fun k => by
      fin_cases k
      · exact hx
      · exact (hf x hx).1)
    rw [(hf x hx).2] at h2
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine ⟨b0, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm, ← Real.le_log_iff_exp_le (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity), mul_comm, ← Real.log_le_iff_le_exp (by positivity)]; linarith
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have lo : Real.exp (τ - δ) / n.choose a ≤ pr m n a c (fun X => X i' = f (X i)) := by
    rw [sp]
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ _ fun x h => (hx x (by simpa using h)).2.1)
    rw [cnt, nsmul_eq_mul]; field_simp
  have up : pr m n a c (fun X => X i' = f (X i)) ≤ Real.exp (τ + δ) / n.choose a := by
    rw [sp]
    refine le_trans (sum_le_card_nsmul _ _ _ fun x h => (hx x (by simpa using h)).2.2) (le_of_eq ?_)
    rw [cnt, nsmul_eq_mul]; field_simp
  have pos : 0 < pr m n a c (fun X => X i' = f (X i)) := lt_of_lt_of_le (by positivity) lo
  refine ⟨pos, ?_⟩
  have l1 := Real.log_le_log (by positivity) lo
  have l2 := Real.log_le_log pos up
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at l1 l2 ⊢
  rw [abs_le]; constructor <;> linarith

lemma tilt_equal {m n a : ℕ} {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (ha : (a : ℝ) = p * n)
    {x : Fin n → Bool} (hx : #{j | x j = true} = a) : tilt p m ![x, x] = -(n / m) := by
  have q0 : 0 < 1 - p := by linarith
  have e : ∀ j, dev p (fun i : Fin 2 => ![x, x] i j) ^ 2 = 4 * (((x j).toNat : ℝ) - p) ^ 2 := by
    intro j; unfold dev; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  unfold tilt
  rw [sum_congr rfl fun j _ => e j, ← mul_sum, sq_bits p hx, ha]
  have : (p * (1 - p))⁻¹ * (4 * (p * n * (1 - 2 * p) + n * p ^ 2)) = 4 * n := by field_simp; ring
  rw [this]; push_cast
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have m0 : (0 : ℝ) < m := by exact_mod_cast h
    field_simp; ring

lemma tilt_opposite {m n : ℕ} (x : Fin n → Bool) :
    tilt (1 / 2) m ![x, fun j => !x j] = n / m := by
  have e : ∀ j, dev (1 / 2) (fun i : Fin 2 => ![x, fun j => !x j] i j) ^ 2 = 0 := by
    intro j; unfold dev; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    cases x j <;> norm_num
  unfold tilt
  rw [sum_congr rfl fun j _ => e j]; push_cast
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have m0 : (0 : ℝ) < m := by exact_mod_cast h
    field_simp; simp

lemma ones_opposite {n a : ℕ} (ha : (a : ℝ) = 1 / 2 * n) {x : Fin n → Bool}
    (hx : #{j | x j = true} = a) : #{j | (!x j) = true} = a := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => x j = true)
  have e : #{j | (!x j) = true} = #{j | ¬ x j = true} := by congr 1
  have : n = 2 * a := by
    have : (n : ℝ) = 2 * a := by linarith
    exact_mod_cast this
  rw [card_univ, Fintype.card_fin] at h
  omega

end MarginPairs
