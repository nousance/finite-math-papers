module

public import Review.BinaryProductProof.CapacityLists
public import Review.BinaryProductProof.SpanningObserve

@[expose] public section

/-! # Square counts and Whitney numbers of a listed table -/

noncomputable section
namespace SignProjection.Spanning.Tables.Terms

open Finset
open scoped Nat

variable {r L K d : ℕ} {T : List (ℕ × ℕ × ℕ)}

theorem resize {g : ℕ → ℚ} {A B : ℕ} (hA : ∀ i, A ≤ i → g i = 0) (hB : ∀ i, B ≤ i → g i = 0) :
    ∑ i ∈ range A, g i = ∑ i ∈ range B, g i := by
  have grow : ∀ A : ℕ, (∀ i, A ≤ i → g i = 0) → ∑ i ∈ range A, g i = ∑ i ∈ range (max A B), g i := by
    intro A hA
    refine sum_subset (range_subset_range.mpr (le_max_left _ _)) fun i _ hi => hA i ?_
    rw [mem_range] at hi; omega
  have grow' : ∑ i ∈ range B, g i = ∑ i ∈ range (max A B), g i := by
    refine sum_subset (range_subset_range.mpr (le_max_right _ _)) fun i _ hi => hB i ?_
    rw [mem_range] at hi; omega
  rw [grow A hA, grow']

/-- The square counts of a table. -/
theorem squares_terms (hv : valid r L K T = true) (low : ∀ i j, entry T i j ≠ 0 → r < min i j) (n : ℕ) :
    (L : ℚ) * gapMap 0 (fun i j => (entry T i j : ℚ)) n = -(pw n (collect 0 (expand r L T)) : ℤ) := by
  let F : ℕ → ℕ → ℚ := fun i j =>
    entry T i j * Nat.stirlingSecond (n+1) (i+1) * Nat.stirlingSecond (n+1) (j+1)
  have late : ∀ i, n+1 ≤ i → (Nat.stirlingSecond (n+1) (i+1) : ℚ) = 0 := fun i hi => by
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero]
  have left : gapMap 0 (fun i j => (entry T i j : ℚ)) n = ∑ i ∈ range K, ∑ j ∈ range K, F i j := by
    change ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), F i j = _
    rw [resize (B := K) (fun i hi => sum_eq_zero fun j _ => by simp only [F]; rw [late i hi]; ring)
      fun i hi => sum_eq_zero fun j _ => by
        simp only [F]; rw [entry_large hv i j (Or.inl (by omega))]; simp]
    refine sum_congr rfl fun i _ => ?_
    exact resize (fun j hj => by simp only [F]; rw [late j hj]; ring)
      fun j hj => by simp only [F]; rw [entry_large hv i j (Or.inr (by omega))]; simp
  have shift : ∀ g : ℕ → ℚ, g 0 = 0 → g K = 0 → ∑ a ∈ range K, g a = ∑ i ∈ range K, g (i+1) := by
    intro g h0 hK
    have := sum_range_succ' g K
    rw [sum_range_succ, h0, hK, add_zero, add_zero] at this
    exact this
  have h := ev2_expand r L K (n+1) (n+1) T hv
  have h' : (ev2 (n+1) (n+1) 0 (expand r L T) : ℚ) = ∑ a ∈ range K, ∑ b ∈ range K,
      -(L * (entry T (a-1) (b-1) : ℚ) * Nat.stirlingSecond (n+1) a * Nat.stirlingSecond (n+1) b) := by
    rw [h]
    push_cast
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rcases a with _ | a
    · simp [part]
    rcases b with _ | b
    · simp [part]
    rw [part, Nat.add_sub_cancel, Nat.add_sub_cancel]
    by_cases z : entry T a b = 0
    · rw [z]; simp
    · have := low a b z
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      push_cast; ring
  let G : ℕ → ℕ → ℚ := fun a b =>
    -(L * (entry T (a-1) (b-1) : ℚ) * Nat.stirlingSecond (n+1) a * Nat.stirlingSecond (n+1) b)
  have h' : (ev2 (n+1) (n+1) 0 (expand r L T) : ℚ) = ∑ a ∈ range K, ∑ b ∈ range K, G a b := h'
  have g1 : ∀ b, G 0 b = 0 := fun b => by simp [G]
  have g2 : ∀ a, G a 0 = 0 := fun a => by simp [G]
  have g3 : ∀ b, G K b = 0 := fun b => by
    by_cases hK : 1 ≤ K
    · simp only [G]; rw [entry_large hv (K-1) (b-1) (Or.inl (by omega))]; simp
    · rw [show K = 0 by omega, g1]
  have g4 : ∀ a, G a K = 0 := fun a => by
    by_cases hK : 1 ≤ K
    · simp only [G]; rw [entry_large hv (a-1) (K-1) (Or.inr (by omega))]; simp
    · rw [show K = 0 by omega, g2]
  rw [pw_collect, h', left, shift (fun a => ∑ b ∈ range K, G a b) (sum_eq_zero fun b _ => g1 b)
    (sum_eq_zero fun b _ => g3 b), mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [shift (G (i+1)) (g2 _) (g4 _), mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [F, G, Nat.add_sub_cancel]
  ring

/-- Every index is at least `r` and the columns fit into the span. -/
def fits (r : ℕ) (T : List (ℕ × ℕ × ℕ)) : Bool := T.all fun t => Nat.ble r t.1 && Nat.blt t.2.1 (2^t.1)

/-- The Whitney numbers of the first kind of a table. -/
theorem weights_terms (hv : valid r L K T = true) (fit : fits r T = true) (n : ℕ) :
    (L : ℚ) * weightMap d (fun i j => (entry T i j : ℚ)) n = (ev (n+1) 0 (weigh d L T) : ℤ) := by
  induction T with
  | nil =>
    change (L : ℚ) * ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), _ = _
    simp [weigh, ev, entry]
  | cons t T ih =>
    obtain ⟨h1, h2, h3, -, h5⟩ := valid_cons hv
    rw [fits, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at fit
    obtain ⟨⟨f1, f2⟩, f3⟩ := fit
    have ih := ih h5 f3
    let F : ℕ → ℕ → ℚ := fun i j => Nat.stirlingSecond (n+1) (i+1) * ((-1)^(j+d) * t.2.2 / j !)
    have one : ∀ p q, q < 2^p → ∑ i ∈ range (n+1), ∑ j ∈ range (2^n),
        (if i = p ∧ j = q then F i j else 0) = F p q := by
      intro p q hq
      by_cases le : p ≤ n
      · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) le
        rw [sum_eq_single_of_mem p (mem_range.mpr (by omega)),
          sum_eq_single_of_mem q (mem_range.mpr (by omega)), ite_eq_left ⟨rfl, rfl⟩]
        · exact fun j _ ne => ite_eq_right fun g => ne g.2
        · exact fun i _ ne => sum_eq_zero fun j _ => ite_eq_right fun g => ne g.1
      · have z : F p q = 0 := by
          simp only [F]; rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp
        rw [z]
        refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ite_eq_right fun g => ?_
        have := mem_range.mp hi
        omega
    have split : weightMap d (fun i j => (entry (t::T) i j : ℚ)) n =
        (F t.1 t.2.1 + if t.1 = t.2.1 then 0 else F t.2.1 t.1) +
          weightMap d (fun i j => (entry T i j : ℚ)) n := by
      have low : t.1 < 2^t.2.1 := lt_of_le_of_lt h1 Nat.lt_two_pow_self
      have two : (F t.1 t.2.1 + if t.1 = t.2.1 then 0 else F t.2.1 t.1) =
          ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), ((if i = t.1 ∧ j = t.2.1 then F i j else 0) +
            if t.1 = t.2.1 then 0 else if i = t.2.1 ∧ j = t.1 then F i j else 0) := by
        simp only [sum_add_distrib]
        rw [one _ _ f2]
        congr 1
        split
        · simp
        · exact (one _ _ low).symm
      rw [two]
      change ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), _ = _ + ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), _
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      beta_reduce
      rw [entry_cons hv]
      by_cases a : i = t.1 ∧ j = t.2.1
      · rw [ite_eq_left (show t.1 = min i j ∧ t.2.1 = max i j by omega), ite_eq_left a]
        by_cases e : t.1 = t.2.1
        · rw [ite_eq_left e]; simp only [F]; push_cast; ring
        · rw [ite_eq_right e, ite_eq_right (by omega)]; simp only [F]; push_cast; ring
      · rw [ite_eq_right a]
        by_cases b : i = t.2.1 ∧ j = t.1
        · rw [ite_eq_left (show t.1 = min i j ∧ t.2.1 = max i j by omega), ite_eq_right (by omega),
            ite_eq_left b]
          simp only [F]; push_cast; ring
        · rw [ite_eq_right (show ¬ (t.1 = min i j ∧ t.2.1 = max i j) by omega), ite_eq_right b, ite_self]
          push_cast; ring
    have term : ∀ i j, j ! * (i+1)! ∣ L * t.2.2 →
        (ev (n+1) 0 (scale (cell d L i j t.2.2) (beta (i+1))) : ℚ) = L * F i j := by
      intro i j h
      rw [ev_scale, onto_ev, onto_eq, cell]
      obtain ⟨k, hk⟩ := h
      have f1 : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have pos : 0 < j ! * (i+1)! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hk' : (L : ℚ) * t.2.2 = j ! * (i+1)! * k := by exact_mod_cast hk
      rw [hk, Nat.mul_div_cancel_left _ pos]
      simp only [F]
      push_cast
      field_simp
      linear_combination -(Nat.stirlingSecond (n+1) (i+1) : ℚ) * hk'
    have dvd := h3 f1
    have d1 : t.2.1 ! * (t.1+1)! ∣ L * t.2.2 :=
      (mul_comm (t.1+1)! t.2.1 ! ▸ Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (Nat.le_succ _))).trans dvd
    have d2 : t.1 ! * (t.2.1+1)! ∣ L * t.2.2 :=
      (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial (Nat.le_succ _)) _).trans dvd
    rw [split, mul_add, ih, weigh, ev_add, Int.cast_add, term _ _ d1]
    split
    · ring
    · rw [ev_add, Int.cast_add, term _ _ d2]; ring

end SignProjection.Spanning.Tables.Terms
