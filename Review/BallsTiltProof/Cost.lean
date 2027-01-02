module

public import Review.BallsTiltProof.Weight
public import Review.BallsFillingProof.Moment

@[expose] public section

/-! The cost of imposing the row sums on independent columns, for several groups of rows at once. -/

noncomputable section
namespace BallsTilt
open Finset
open scoped Classical

variable {Γ : Type} [Fintype Γ] {n : ℕ}

/-- One draw: a word for each group. It is uniform among the words with the prescribed totals. -/
def draw {k : Γ → ℕ} (T : Γ → Fin n → ℕ) (j : Fin n) (z : ∀ g, Fin (k g) → Bool) : ℝ :=
  ∏ g, if z g ∈ BallsFill.words (Fin (k g)) (T g j) then ((k g).choose (T g j) : ℝ)⁻¹ else 0

variable {k : Γ → ℕ} {T : Γ → Fin n → ℕ}

lemma draw_law (hT : ∀ g j, T g j ≤ k g) : Law (draw (k := k) T) := by
  refine ⟨fun j z => prod_nonneg fun g _ => by split_ifs <;> positivity, fun j => ?_⟩
  unfold draw
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun g => (univ : Finset (Fin (k g) → Bool)))
    (fun g y => if y ∈ BallsFill.words (Fin (k g)) (T g j) then ((k g).choose (T g j) : ℝ)⁻¹ else 0)]
  refine prod_eq_one fun g _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : #((univ : Finset (Fin (k g) → Bool)).filter fun y => y ∈ BallsFill.words (Fin (k g)) (T g j)) = (k g).choose (T g j) := by
    rw [filter_mem_eq_inter, univ_inter, BallsFill.card_words, Fintype.card_fin]
  rw [this]
  exact mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos (hT g j)).ne')

/-- All row sums are d. -/
def RowSums (d : ℕ) (ω : Fin n → ∀ g, Fin (k g) → Bool) : Prop := ∀ g i, ∑ j, BallsFill.val (ω j g i) = (d : ℤ)

lemma pr_rows (d : ℕ) : pr (draw (k := k) T) (RowSums d) =
    ∏ g, (BallsFill.cnt (T g) (fun _ : Fin (k g) => (d : ℤ)) : ℝ) / ∏ j, ((k g).choose (T g j) : ℝ) := by
  have h1 : ∀ ω : Fin n → ∀ g, Fin (k g) → Bool, (∏ j, draw T j (ω j)) * (if RowSums d ω then 1 else 0) =
      ∏ g, ((∏ j, if ω j g ∈ BallsFill.words (Fin (k g)) (T g j) then ((k g).choose (T g j) : ℝ)⁻¹ else 0) *
        if ∀ i, ∑ j, BallsFill.val (ω j g i) = (d : ℤ) then 1 else 0) := by
    intro ω
    rw [prod_mul_distrib, prod_ite_zero, prod_const_one]
    unfold draw
    rw [prod_comm]
    congr 1
    unfold RowSums; simp
  unfold pr ex
  simp only [h1]
  rw [← (Equiv.piComm fun (g : Γ) (_ : Fin n) => Fin (k g) → Bool).sum_comp]
  have h2 := prod_univ_sum (fun g => (univ : Finset (Fin n → Fin (k g) → Bool))) (fun g y =>
    (∏ j, if y j ∈ BallsFill.words (Fin (k g)) (T g j) then ((k g).choose (T g j) : ℝ)⁻¹ else 0) *
        if ∀ i, ∑ j, BallsFill.val (y j i) = (d : ℤ) then 1 else 0)
  rw [Fintype.piFinset_univ] at h2
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · rfl
  refine prod_congr rfl fun g _ => ?_
  have h3 : ∀ y : Fin n → Fin (k g) → Bool, (∏ j, if y j ∈ BallsFill.words (Fin (k g)) (T g j) then ((k g).choose (T g j) : ℝ)⁻¹ else 0) *
      (if ∀ i, ∑ j, BallsFill.val (y j i) = (d : ℤ) then 1 else 0) =
        if (∀ j, y j ∈ BallsFill.words (Fin (k g)) (T g j)) ∧ ∀ i, ∑ j, BallsFill.val (y j i) = (d : ℤ) then (∏ j, ((k g).choose (T g j) : ℝ))⁻¹ else 0 := by
    intro y
    rw [prod_ite_zero, prod_inv_distrib]
    by_cases a : ∀ j, y j ∈ BallsFill.words (Fin (k g)) (T g j)
    · by_cases b : ∀ i, ∑ j, BallsFill.val (y j i) = (d : ℤ) <;> simp [a, b]
    · simp [a]
  simp only [h3]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 2
  unfold BallsFill.cnt
  congr 1; ext y; simp [Fintype.mem_piFinset]

/-- With at most κ rows in each group the row sums cost at most (6 κ n)^(κ |Γ|). -/
theorem row_cost (hn : 1 ≤ n) {d κ : ℕ} (hκ : 1 ≤ κ) (hk : ∀ g, 1 ≤ k g ∧ k g ≤ κ) (hT : ∀ g j, T g j ≤ k g) (htot : ∀ g, ∑ j, T g j = k g * d) :
    (((6 * κ * n : ℕ) : ℝ) ^ (κ * Fintype.card Γ))⁻¹ ≤ pr (draw (k := k) T) (RowSums d) := by
  rw [pr_rows]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have q1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have one : ∀ g, (((6 * κ * n : ℕ) : ℝ) ^ κ)⁻¹ ≤ (BallsFill.cnt (T g) (fun _ : Fin (k g) => (d : ℤ)) : ℝ) / ∏ j, ((k g).choose (T g j) : ℝ) := by
    intro g
    have : Nonempty (Fin (k g)) := ⟨⟨0, (hk g).1⟩⟩
    have h := BallsFill.cnt_lower (H := Fin (k g)) hn (T g) d (by rw [Fintype.card_fin]; exact htot g)
    rw [Fintype.card_fin] at h
    have p : (0 : ℝ) < ∏ j, ((k g).choose (T g j) : ℝ) := prod_pos fun j _ => by exact_mod_cast Nat.choose_pos (hT g j)
    have k1 : (1 : ℝ) ≤ k g := by exact_mod_cast (hk g).1
    have k2 : (k g : ℝ) ≤ κ := by exact_mod_cast (hk g).2
    have s1 : √(k g : ℝ) ≤ κ := (Real.sqrt_le_sqrt k2).trans (Real.sqrt_le_self_iff.2 (Or.inr q1) |>.trans le_rfl)
    have s2 : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.2 (Or.inr n1)
    have b1 : 2 * (2 * √(k g : ℝ) + 1) ^ (k g - 1) * √(n : ℝ) ^ (k g - 1) ≤ ((6 * κ * n : ℕ) : ℝ) ^ κ := by
      have m : (1 : ℝ) ≤ 6 * κ * n := by nlinarith
      calc _ ≤ 2 * (3 * (κ : ℝ)) ^ (k g - 1) * (n : ℝ) ^ (k g - 1) := by gcongr; linarith
        _ = 2 * (3 * κ * n) ^ (k g - 1) := by rw [mul_assoc, ← mul_pow]
        _ ≤ (6 * κ * n) * (6 * κ * n) ^ (k g - 1) := by gcongr <;> nlinarith
        _ = (6 * κ * n) ^ (k g) := by rw [← pow_succ', Nat.sub_add_cancel (hk g).1]
        _ ≤ (6 * κ * n) ^ κ := pow_le_pow_right₀ m (hk g).2
        _ = _ := by push_cast; ring
    have q0 : (0 : ℝ) < ((6 * κ * n : ℕ) : ℝ) ^ κ := by positivity
    rw [le_div_iff₀ p, inv_mul_le_iff₀ q0]
    exact h.trans (mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg _))
  calc _ = ∏ _g : Γ, (((6 * κ * n : ℕ) : ℝ) ^ κ)⁻¹ := by rw [prod_const, card_univ, pow_mul, inv_pow]
    _ ≤ _ := by gcongr with g _; exact one g

end BallsTilt
