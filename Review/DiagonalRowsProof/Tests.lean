module

public import Review.DiagonalRowsProof.Moments

@[expose] public section

/-! # The three tests under the product law -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

variable {t n a : ℕ} {p : ℝ}

lemma split_eq (hb : 0 < n.choose a) (i : Fin t) (F G : (Fin t → Fin n → Bool) → ℝ)
    (h : ∀ z ∈ lists t n a, ∑ x ∈ words n a, F (Function.update z i x) = n.choose a * G z) :
    ∑ z ∈ lists t n a, F z = ∑ z ∈ lists t n a, G z := by
  have b0 : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have := lists_split (n := n) (a := a) i F
  rw [sum_congr rfl h, ← sum_mul, ← mul_sum, mul_comm] at this
  exact mul_left_cancel₀ b0 this

lemma split_le (hb : 0 < n.choose a) (i : Fin t) (F G : (Fin t → Fin n → Bool) → ℝ)
    (h : ∀ z ∈ lists t n a, ∑ x ∈ words n a, F (Function.update z i x) ≤ n.choose a * G z) :
    ∑ z ∈ lists t n a, F z ≤ ∑ z ∈ lists t n a, G z := by
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast hb
  have := (lists_split (n := n) (a := a) i F).le.trans (sum_le_sum h)
  rw [← sum_mul, ← mul_sum, mul_comm] at this
  exact le_of_mul_le_mul_left this b0

lemma sum_const_lists (G : ℝ) : ∑ _z ∈ lists t n a, G = (n.choose a : ℝ) ^ t * G := by
  rw [sum_const, card_lists, nsmul_eq_mul]; push_cast; rfl

lemma mem_lists {z : Fin t → Fin n → Bool} (hz : z ∈ lists t n a) (i : Fin t) : z i ∈ words n a := Fintype.mem_piFinset.1 hz i

lemma abs_bit (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) : |bit p b| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; exact bit_sq p0 p1 b

/-! ## One further row -/

theorem one_mean (hn : 2 ≤ n) (hb : 0 < n.choose a) (ha : (a : ℝ) = p * n) {u : Fin n → Bool} (hu : u ∈ words n a) :
    ∑ z ∈ lists 1 n a, (∑ l, bit p (u l) * bit p (z 0 l)) ^ 2 / n = (n.choose a : ℝ) ^ 1 * ((p * (1 - p)) ^ 2 * n / (n - 1)) := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← sum_const_lists]
  apply split_eq hb 0
  intro z _
  simp only [Function.update_self]
  rw [← sum_div, second_eq hn ha, bit_sum ha hu, sq_word ha hu]
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

theorem one_second (p0 : 0 ≤ p) (p1 : p ≤ 1) (hn : 2 ≤ n) (h : a ≤ n) (ha : (a : ℝ) = p * n) (u : Fin n → Bool) :
    ∑ z ∈ lists 1 n a, ((∑ l, bit p (u l) * bit p (z 0 l)) ^ 2 / n) ^ 2 ≤ (n.choose a : ℝ) ^ 1 * 2304 := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← sum_const_lists]
  apply split_le (Nat.choose_pos h) 0
  intro z _
  simp only [Function.update_self]
  have := fourth_le (B := n) (by omega) h ha (fun l => bit p (u l)) (fun l => abs_bit p0 p1 _) (by linarith) (sum_sq_bit p0 p1 u)
  calc _ = (∑ x ∈ words n a, (∑ l, bit p (u l) * bit p (x l)) ^ 4) / n ^ 2 := by
        rw [sum_div]; exact sum_congr rfl fun x _ => by ring
    _ ≤ 2304 * (n : ℝ) ^ 2 * n.choose a / n ^ 2 := by gcongr
    _ = _ := by field_simp

/-! ## Three further rows -/

/-- The set where two rows differ. -/
def dif (x y : Fin n → Bool) : Finset (Fin n) := univ.filter fun l => x l ≠ y l

lemma dif_card (ha : (a : ℝ) = p * n) {x y : Fin n → Bool} (hx : x ∈ words n a) (hy : y ∈ words n a) :
    (#(dif x y) : ℝ) = 2 * (n * (p * (1 - p))) - 2 * lap p x y := by
  have : (#(dif x y) : ℝ) = ∑ l, (bit p (x l) - bit p (y l)) ^ 2 := by
    unfold dif; rw [card_filter]; push_cast
    refine sum_congr rfl fun l _ => ?_
    unfold bit; cases x l <;> cases y l <;> simp <;> ring
  rw [this]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib]
  rw [sq_word ha hx, sq_word ha hy]
  unfold lap
  rw [mul_sum]
  have : ∑ l, 2 * bit p (x l) * bit p (y l) = ∑ l, 2 * (bit p (x l) * bit p (y l)) := sum_congr rfl fun _ _ => by ring
  rw [this]; ring

lemma dif_ne_one (ha : (a : ℝ) = p * n) {x y : Fin n → Bool} (hx : x ∈ words n a) (hy : y ∈ words n a) : #(dif x y) ≠ 1 := by
  intro e
  obtain ⟨l, hl⟩ := card_eq_one.1 e
  have s0 : ∑ j, (bit p (x j) - bit p (y j)) = 0 := by rw [sum_sub_distrib, bit_sum ha hx, bit_sum ha hy, sub_zero]
  have ml : l ∈ dif x y := by rw [hl]; exact mem_singleton_self l
  rw [sum_eq_single l] at s0
  · have := (mem_filter.1 ml).2
    revert s0 this; unfold bit; cases x l <;> cases y l <;> simp <;> intro h <;> linarith
  · intro j _ hj
    have : j ∉ dif x y := by rw [hl, mem_singleton]; exact hj
    have : x j = y j := by by_contra h; exact this (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [this, sub_self]
  · intro h; exact absurd (mem_univ l) h

/-- The average over the split of two rows, as a function of the set I where they differ. -/
def core (p : ℝ) (I : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  (∑ l ∈ I, bit p (x l) ^ 2 - (∑ l ∈ I, bit p (x l)) ^ 2) / ((#I : ℝ) - 1)

lemma ind_form (I : Finset (Fin n)) (x : Fin n → Bool) : ∑ l ∈ I, bit p (x l) = ∑ l, (if l ∈ I then (1 : ℝ) else 0) * bit p (x l) := by
  simp [ite_mul, sum_ite_mem]

lemma ind_sum (I : Finset (Fin n)) : ∑ l, (if l ∈ I then (1 : ℝ) else 0) = #I := by simp

lemma ind_sq (I : Finset (Fin n)) : ∑ l, (if l ∈ I then (1 : ℝ) else 0) ^ 2 = #I := by simp

lemma core_mean (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) (I : Finset (Fin n)) (hI : #I ≠ 1) :
    ∑ x ∈ words n a, core p I x = n.choose a * (p * (1 - p) * #I / (n - 1)) := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have I1 : (#I : ℝ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hI
  have N1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold core
  rw [← sum_div, sum_sub_distrib]
  simp only [ind_form I]
  rw [second_eq hn ha, ind_sum, ind_sq, sum_comm]
  have : ∀ l, ∑ x ∈ words n a, bit p (x l) ^ 2 = n.choose a * (p * (1 - p)) := by
    intro l
    have := cov_values hn ha l l
    rw [if_pos rfl] at this
    rw [← this]; unfold cov; exact sum_congr rfl fun _ _ => sq _
  rw [sum_congr rfl fun l _ => this l, sum_const, nsmul_eq_mul]
  field_simp
  ring

lemma core_second (p0 : 0 ≤ p) (p1 : p ≤ 1) (hn : 0 < n) (h : a ≤ n) (ha : (a : ℝ) = p * n) (I : Finset (Fin n)) (hI : #I ≠ 1) :
    ∑ x ∈ words n a, core p I x ^ 2 ≤ n.choose a * 20000 := by
  rcases Nat.eq_zero_or_pos #I with e | e
  · have : I = ∅ := card_eq_zero.1 e
    subst this
    simp only [core, sum_empty]; simp
  have I2 : (2 : ℝ) ≤ #I := by exact_mod_cast (by omega : 2 ≤ #I)
  have F := fourth_le (B := #I) hn h ha (fun l => if l ∈ I then (1 : ℝ) else 0) (fun l => by split_ifs <;> simp) (by linarith) (ind_sq I).le
  simp only [← ind_form I] at F
  have pt : ∀ x : Fin n → Bool, core p I x ^ 2 ≤ 8 + 8 / (#I : ℝ) ^ 2 * (∑ l ∈ I, bit p (x l)) ^ 4 := by
    intro x
    unfold core
    have d0 : ∑ l ∈ I, bit p (x l) ^ 2 ≤ #I := (sum_le_card_nsmul _ _ 1 fun j _ => bit_sq p0 p1 _).trans (by simp)
    have d1 : 0 ≤ ∑ l ∈ I, bit p (x l) ^ 2 := by positivity
    obtain ⟨S, hS⟩ : ∃ S, S = (∑ l ∈ I, bit p (x l)) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = (∑ l ∈ I, bit p (x l) ^ 2) := ⟨_, rfl⟩
    rw [← hD] at d0 d1 ⊢
    rw [← hS]
    have k : (#I : ℝ) / 2 ≤ #I - 1 := by linarith
    rw [div_pow]
    calc _ ≤ (2 * (#I : ℝ) ^ 2 + 2 * S ^ 4) / ((#I : ℝ) / 2) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg (D + S ^ 2), mul_le_mul d0 d0 d1 (by linarith)]
      _ = _ := by field_simp; ring
  calc _ ≤ ∑ x ∈ words n a, (8 + 8 / (#I : ℝ) ^ 2 * (∑ l ∈ I, bit p (x l)) ^ 4) := sum_le_sum fun x _ => pt x
    _ = 8 * n.choose a + 8 / (#I : ℝ) ^ 2 * ∑ x ∈ words n a, (∑ l ∈ I, bit p (x l)) ^ 4 := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_words, nsmul_eq_mul]; ring
    _ ≤ 8 * n.choose a + 8 / (#I : ℝ) ^ 2 * (2304 * (#I : ℝ) ^ 2 * n.choose a) := by gcongr
    _ = n.choose a * 18440 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem three_mean (hn : 2 ≤ n) (hb : 0 < n.choose a) (ha : (a : ℝ) = p * n) :
    ∑ z ∈ lists 3 n a, core p (dif (z 0) (z 1)) (z 2) = (n.choose a : ℝ) ^ 3 * (2 * n * (p * (1 - p)) ^ 2 / (n - 1)) := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have N1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [split_eq hb 2 _ (fun z => p * (1 - p) * (2 * (n * (p * (1 - p))) - 2 * lap p (z 0) (z 1)) / (n - 1))]
  · have e : ∀ z : Fin 3 → Fin n → Bool, p * (1 - p) * (2 * (n * (p * (1 - p))) - 2 * lap p (z 0) (z 1)) / ((n : ℝ) - 1) =
        2 * n * (p * (1 - p)) ^ 2 / (n - 1) - 2 * (p * (1 - p)) / (n - 1) * lap p (z 0) (z 1) := by intro z; field_simp
    simp only [e]
    rw [sum_sub_distrib, ← mul_sum, lap_mean hb ha hn (by decide), mul_zero, sub_zero, sum_const_lists]
  · intro z hz
    have e0 : ∀ x, Function.update z 2 x 0 = z 0 := fun x => Function.update_of_ne (by decide) _ _
    have e1 : ∀ x, Function.update z 2 x 1 = z 1 := fun x => Function.update_of_ne (by decide) _ _
    simp only [e0, e1, Function.update_self]
    rw [core_mean hn ha _ (dif_ne_one ha (mem_lists hz 0) (mem_lists hz 1)), dif_card ha (mem_lists hz 0) (mem_lists hz 1)]

theorem three_second (p0 : 0 ≤ p) (p1 : p ≤ 1) (hn : 0 < n) (h : a ≤ n) (ha : (a : ℝ) = p * n) :
    ∑ z ∈ lists 3 n a, core p (dif (z 0) (z 1)) (z 2) ^ 2 ≤ (n.choose a : ℝ) ^ 3 * 20000 := by
  rw [← sum_const_lists]
  apply split_le (Nat.choose_pos h) 2
  intro z hz
  have e0 : ∀ x, Function.update z 2 x 0 = z 0 := fun x => Function.update_of_ne (by decide) _ _
  have e1 : ∀ x, Function.update z 2 x 1 = z 1 := fun x => Function.update_of_ne (by decide) _ _
  simp only [e0, e1, Function.update_self]
  exact core_second p0 p1 hn h ha _ (dif_ne_one ha (mem_lists hz 0) (mem_lists hz 1))

/-! ## The cubic test -/

/-- The sum of the products of three rows. -/
def tri (p : ℝ) (z : Fin 3 → Fin n → Bool) : ℝ := ∑ l, bit p (z 0 l) * bit p (z 1 l) * bit p (z 2 l)

theorem tri_mean (hn : 2 ≤ n) (hb : 0 < n.choose a) (ha : (a : ℝ) = p * n) :
    ∑ z ∈ lists 3 n a, tri p z ^ 2 / n = (n.choose a : ℝ) ^ 3 * ((p * (1 - p)) ^ 3 * n * (n - 2) / (n - 1) ^ 2) := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have N1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have N0 : (n : ℝ) ≠ 0 := by linarith
  rw [split_eq hb 2 _ (fun z => p * (1 - p) / (n - 1) * (∑ l, (bit p (z 0 l) * bit p (z 1 l)) ^ 2 - lap p (z 0) (z 1) ^ 2 / n))]
  · rw [← sum_const_lists]
    apply split_eq hb 1
    intro z hz
    have e0 : ∀ x, Function.update z 1 x 0 = z 0 := fun x => Function.update_of_ne (by decide) _ _
    simp only [e0, Function.update_self]
    rw [← mul_sum, sum_sub_distrib, ← sum_div]
    unfold lap
    rw [second_eq hn ha, bit_sum ha (mem_lists hz 0), sq_word ha (mem_lists hz 0), sum_comm]
    have : ∀ l, ∑ x ∈ words n a, (bit p (z 0 l) * bit p (x l)) ^ 2 = bit p (z 0 l) ^ 2 * (n.choose a * (p * (1 - p))) := by
      intro l
      have := cov_values hn ha l l
      rw [if_pos rfl] at this
      rw [← this]; unfold cov; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [sum_congr rfl fun l _ => this l, ← sum_mul, sq_word ha (mem_lists hz 0)]
    field_simp
    ring
  · intro z hz
    have e0 : ∀ x, Function.update z 2 x 0 = z 0 := fun x => Function.update_of_ne (by decide) _ _
    have e1 : ∀ x, Function.update z 2 x 1 = z 1 := fun x => Function.update_of_ne (by decide) _ _
    simp only [tri, e0, e1, Function.update_self]
    rw [← sum_div, second_eq hn ha]
    unfold lap
    field_simp

theorem tri_second (p0 : 0 ≤ p) (p1 : p ≤ 1) (hn : 2 ≤ n) (h : a ≤ n) (ha : (a : ℝ) = p * n) :
    ∑ z ∈ lists 3 n a, (tri p z ^ 2 / n) ^ 2 ≤ (n.choose a : ℝ) ^ 3 * 2304 := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← sum_const_lists]
  apply split_le (Nat.choose_pos h) 2
  intro z hz
  have e0 : ∀ x, Function.update z 2 x 0 = z 0 := fun x => Function.update_of_ne (by decide) _ _
  have e1 : ∀ x, Function.update z 2 x 1 = z 1 := fun x => Function.update_of_ne (by decide) _ _
  simp only [tri, e0, e1, Function.update_self]
  have w1 : ∀ l, |bit p (z 0 l) * bit p (z 1 l)| ≤ 1 := by
    intro l; rw [abs_mul]; exact mul_le_one₀ (abs_bit p0 p1 _) (abs_nonneg _) (abs_bit p0 p1 _)
  have := fourth_le (B := n) (by omega) h ha (fun l => bit p (z 0 l) * bit p (z 1 l)) w1 (by linarith)
    ((sum_le_card_nsmul _ _ 1 fun j _ => (sq_le_one_iff_abs_le_one _).2 (w1 j)).trans (by simp))
  calc _ = (∑ x ∈ words n a, (∑ l, bit p (z 0 l) * bit p (z 1 l) * bit p (x l)) ^ 4) / n ^ 2 := by
        rw [sum_div]; exact sum_congr rfl fun x _ => by ring
    _ ≤ 2304 * (n : ℝ) ^ 2 * n.choose a / n ^ 2 := by gcongr
    _ = _ := by field_simp

end DiagonalRows
